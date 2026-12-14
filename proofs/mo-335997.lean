import OMAStatements.S_mo_335997

/-
Crux. For every field k, let Z be the scheme-theoretic image in P²_k × P¹_k
of the generic point with homogeneous coordinates ([s:t:1], [t²:-s²]),
where s and t are indeterminates over k. Let f : Z ⟶ P²_k be the first
projection and let y be the point with coordinates [0:0:1].
There exists an isomorphism e : f.fiber y ≅ P¹_κ(y) such that
e.hom followed by the structure morphism P¹_κ(y) ⟶ Spec κ(y) equals
f.fiberToSpecResidueField y.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization

universe u v

noncomputable section

local instance (R : Type u) [CommRing R] (ι : Type v) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R) :=
  MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {ι : Type v}

private abbrev G := MvPolynomial.homogeneousSubmodule ι R

private lemma x_mem (i : ι) : X (R := R) i ∈ G R 1 := isHomogeneous_X R i

private def ratio (i j : ι) : Away (G R) (X i) :=
  Away.mk (G R) (x_mem R i) 1 (X j) (by simpa using x_mem R j)

private lemma ratio_self (i : ι) : ratio R i i = 1 := by
  apply HomogeneousLocalization.val_injective
  unfold ratio
  rw [Away.val_mk, HomogeneousLocalization.val_one]
  convert Localization.mk_self (Submonoid.pow (X (R := R) i) 1) using 2
  simp [Submonoid.pow]
  rfl

private def constants (i : ι) : R →+* Away (G R) (X i) :=
  (fromZeroRingHom (G R) _).comp ((GradedRing.projZeroRingHom' (G R)).comp C)

private def chartIn (i : ι) :
    MvPolynomial {j : ι // j ≠ i} R →+* Away (G R) (X i) :=
  eval₂Hom (constants R i) (fun j => ratio R i j.1)

private def chartOut (i : ι) :
    Away (G R) (X i) →+* MvPolynomial {j : ι // j ≠ i} R := by
  classical
  let e : MvPolynomial ι R →+* MvPolynomial {j : ι // j ≠ i} R :=
    eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩)
  exact (Localization.awayLift e (X i) (by simp [e])).comp
    (algebraMap (Away (G R) (X i)) (Localization.Away (X (R := R) i)))

private lemma chartOut_ratio (i : ι) (j : {j : ι // j ≠ i}) :
    chartOut R i (ratio R i j.1) = X j := by
  classical
  unfold chartOut ratio
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk _ _ _ 1 (by simp)]
  simp [j.2]

private lemma chartOut_constants (i : ι) (r : R) :
    chartOut R i (constants R i r) = C r := by
  classical
  unfold chartOut constants
  have h : (GradedRing.projZeroRingHom' (G R)) (C r) =
      (⟨C r, isHomogeneous_C ι r⟩ : G R 0) :=
    GradedRing.projZeroRingHom'_apply_coe (𝒜 := G R) ⟨C r, isHomogeneous_C ι r⟩
  simp only [RingHom.comp_apply, h, HomogeneousLocalization.algebraMap_apply]
  let f : MvPolynomial ι R →+* MvPolynomial {j : ι // j ≠ i} R :=
    eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩)
  have hf : f (X i) * 1 = 1 := by simp [f]
  have hl := Localization.awayLift_mk f (X i) (C r) 1 hf 0
  change Localization.awayLift f _ _ (Localization.mk (C r) ⟨1, _⟩) = C r
  simpa only [pow_zero, mul_one, f, eval₂Hom_C] using hl

private lemma chartOut_comp (i : ι) :
    (chartOut R i).comp (chartIn R i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [chartIn, chartOut_constants]
  · intro j
    simp [chartIn, chartOut_ratio]

private lemma chartIn_surj [Fintype ι] (i : ι) :
    Function.Surjective (chartIn R i) := by
  classical
  let A := (chartIn R i).range
  have hconst (a : G R (ι := ι) 0) : fromZeroRingHom (G R) _ a ∈ A := by
    have ha : (↑a : MvPolynomial ι R) ∈ (1 : Submodule R (MvPolynomial ι R)) := by
      simpa only [homogeneousSubmodule_zero] using a.2
    rcases Submodule.mem_one.mp ha with ⟨r, hr⟩
    refine ⟨C r, ?_⟩
    simp only [chartIn, eval₂Hom_C, constants, RingHom.comp_apply]
    congr 1
    rw [MvPolynomial.algebraMap_eq] at hr
    have hh : (⟨C r, isHomogeneous_C ι r⟩ : G R (ι := ι) 0) = a := Subtype.ext hr
    rw [← hh]
    exact GradedRing.projZeroRingHom'_apply_coe (𝒜 := G R) ⟨C r, isHomogeneous_C ι r⟩
  let B : Subalgebra (G R (ι := ι) 0) (Away (G R) (X i)) :=
    { A with algebraMap_mem' := hconst }
  have hadd : Algebra.adjoin (G R (ι := ι) 0) (Set.range (X (R := R) (σ := ι))) = ⊤ := by
    let T := Algebra.adjoin (G R (ι := ι) 0) (Set.range (X (R := R) (σ := ι)))
    have h (p : MvPolynomial ι R) : p ∈ T := by
      induction p using MvPolynomial.induction_on with
      | C r => exact T.algebraMap_mem ⟨C r, isHomogeneous_C ι r⟩
      | add p q hp hq => exact T.add_mem hp hq
      | mul_X p j hp => exact T.mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
    exact top_unique (fun {p} _ => h p)
  have hvar (j : ι) : ratio R i j ∈ B := by
    by_cases h : j = i
    · subst j
      rw [ratio_self]
      exact B.one_mem
    · exact show ratio R i j ∈ A from ⟨X ⟨j, h⟩, by simp [chartIn]⟩
  have htop : (⊤ : Submodule (G R (ι := ι) 0) (Away (G R) (X i))) ≤ B.toSubmodule := by
    rw [← Away.span_mk_prod_pow_eq_top (x_mem R i) X hadd (fun _ => 1) (x_mem R),
      Submodule.span_le]
    rintro _ ⟨a, m, hm, rfl⟩
    have hs : (∑ j, m j) = a := by simpa using hm
    have he : Away.mk (G R) (x_mem R i) a (∏ j, X j ^ m j)
        (hm ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => x_mem R j) =
        ∏ j, ratio R i j ^ m j := by
      apply HomogeneousLocalization.val_injective
      change _ = (algebraMap (Away (G R) (X i)) (Localization.Away (X (R := R) i))) _
      simp only [Away.val_mk, map_prod, map_pow, HomogeneousLocalization.algebraMap_apply,
        ratio, Localization.mk_pow, Localization.mk_prod]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, pow_one]
      rw [Finset.prod_pow_eq_pow_sum, hs]
    rw [he]
    exact show _ ∈ B from prod_mem (fun j _ => pow_mem (hvar j) _)
  intro z
  have hz : z ∈ (⊤ : Submodule (G R (ι := ι) 0) (Away (G R) (X i))) := Submodule.mem_top
  have hzB : z ∈ B.toSubmodule := htop hz
  exact show z ∈ A from hzB

private def chartEquiv [Fintype ι] (i : ι) :
    MvPolynomial {j : ι // j ≠ i} R ≃+* Away (G R) (X i) :=
  RingEquiv.ofBijective (chartIn R i) ⟨
    (show Function.LeftInverse (chartOut R i) (chartIn R i) from
      fun p => DFunLike.congr_fun (chartOut_comp R i) p).injective,
    chartIn_surj R i⟩

private lemma irrelevant_le_X :
    (HomogeneousIdeal.irrelevant (G R (ι := ι))).toIdeal ≤
      Ideal.span (Set.range (X (R := R) (σ := ι))) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro p hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨d, hd, hp⟩ := hp
  change p ∈ Ideal.span (Set.range (X (R := R) (σ := ι)))
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hdeg := ((mem_homogeneousSubmodule d p).mp hp).degree_eq_sum_deg_support hm
  by_contra! h
  have hz : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  subst m
  simp at hdeg
  omega

private def standardCover :
    (Proj (G R (ι := ι))).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (G R) (X (R := R))
    (fun i => x_mem R i) (fun _ => Nat.one_pos) (irrelevant_le_X R)

open OMA.S_mo_335997

private abbrev projective (R : CommRingCat.{u}) (n : ℕ) :=
  Proj (G R (ι := Fin (n + 1)))

private lemma chart_over_base (R : CommRingCat.{u}) (n : ℕ) (i : Fin (n + 1)) :
    (standardCover R).f i ≫ projectiveSpaceToSpec R n =
      Spec.map (CommRingCat.ofHom (constants R i)) := by
  change Proj.awayι (G R) (X i) (x_mem R i) Nat.one_pos ≫
    (Proj.toSpecZero (G R) ≫ _) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma projective_smooth (R : CommRingCat.{u}) (n : ℕ) :
    Smooth (projectiveSpaceToSpec R n) := by
  let 𝒰 := (standardCover R (ι := Fin (n + 1))).openCover
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by
    change IsAffine (Spec (CommRingCat.of (Away (G R) (X (R := R) i))))
    infer_instance
  rw [HasRingHomProperty.iff_of_source_openCover (P := @Smooth.{u})
    𝒰]
  intro i
  rw [show (standardCover R).openCover.f i ≫ _ = _ from chart_over_base R n i]
  apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp
  let j : Fin (n + 1) := i
  change Smooth (Spec.map (CommRingCat.ofHom (constants R j)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have hmap : ((chartEquiv R j).toRingHom).comp
      (algebraMap R (MvPolynomial {l // l ≠ j} R)) = constants R j := by
    ext r : 1
    change chartIn R j (C r) = constants R j r
    exact eval₂Hom_C _ _ r
  change (constants R j).Smooth
  rw [← hmap]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩)
    (RingHom.Smooth.of_bijective (chartEquiv R j).bijective)

private def projectiveGenericPoint [IsDomain R] [Nonempty ι] : Proj (G R (ι := ι)) :=
  ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance, by
    intro h
    let i : ι := Classical.choice inferInstance
    have hX : X (R := R) i ∈ (⊥ : HomogeneousIdeal (G R)) :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem (G R) Nat.one_pos (x_mem R i))
    change X (R := R) i ∈ (⊥ : HomogeneousIdeal (G R)).toIdeal at hX
    rw [HomogeneousIdeal.toIdeal_bot] at hX
    exact (X_ne_zero (R := R) (s := i)) (Ideal.mem_bot.mp hX)⟩

private lemma projective_irreducible [IsDomain R] [Nonempty ι] :
    IrreducibleSpace (Proj (G R (ι := ι))) := by
  let g : Proj (G R (ι := ι)) := projectiveGenericPoint R
  have hd : Dense ({g} : Set (Proj (G R (ι := ι)))) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens (G R)).exists_subset_of_mem_open hx hU
    have hg : g ∈ Proj.basicOpen (G R) p := by
      rw [Proj.mem_basicOpen]
      change p ∉ (⊥ : HomogeneousIdeal (G R))
      intro hz
      change p ∈ (⊥ : HomogeneousIdeal (G R)).toIdeal at hz
      rw [HomogeneousIdeal.toIdeal_bot] at hz
      have he : p = 0 := Ideal.mem_bot.mp hz
      exact (Proj.mem_basicOpen (G R) p x).mp hp (he ▸ zero_mem _)
    exact ⟨g, hsub hg, rfl⟩
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set (Proj (G R (ι := ι))))
  rw [← hd.closure_eq]
  exact isIrreducible_singleton.closure

private lemma projective_integral (K : CommRingCat.{u}) [IsDomain K] (n : ℕ) :
    IsIntegral (projective K n) := by
  letI : IrreducibleSpace (projective K n) :=
    projective_irreducible K (ι := Fin (n + 1))
  let 𝒰 := (standardCover K (ι := Fin (n + 1))).openCover
  letI : Fintype 𝒰.I₀ := by change Fintype (Fin (n + 1)); infer_instance
  haveI (i : 𝒰.I₀) : IsReduced (𝒰.X i) := by
    change IsReduced (Spec (CommRingCat.of (Away (G K) (X i))))
    letI : IsDomain (Away (G K) (X i)) :=
      (chartEquiv K i).symm.injective.isDomain (chartEquiv K i).symm.toRingHom
    infer_instance
  letI : IsReduced (projective K n) := IsReduced.of_openCover _ 𝒰
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma projective_variety (K : CommRingCat.{u}) [IsDomain K] (n : ℕ) :
    IsVarietyOver (projectiveSpaceToSpec K n) := by
  letI := projective_smooth K n
  let 𝒰 := (standardCover K (ι := Fin (n + 1))).openCover
  letI : Finite 𝒰.I₀ := by change Finite (Fin (n + 1)); infer_instance
  letI (i : 𝒰.I₀) : CompactSpace (𝒰.X i) := by
    change CompactSpace (Spec (CommRingCat.of (Away (G K) (X (R := K) i))))
    infer_instance
  letI : CompactSpace (projective K n) := 𝒰.compactSpace
  exact ⟨projective_integral K n, inferInstance, inferInstance, inferInstance⟩



private abbrev coord (k : Type u) [Field k] := MvPolynomial (Fin 3) k

private def equation (k : Type u) [Field k] : coord k :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2

private abbrev singularRing (k : Type u) [Field k] :=
  coord k ⧸ Ideal.span {equation k}

private lemma singularRing_not_formallySmooth (k : Type u) [Field k] :
    ¬ Algebra.FormallySmooth k (singularRing k) := by
  classical
  intro hs
  let N : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ 3}
  let B := Polynomial k ⧸ N
  let z : B := Ideal.Quotient.mk N Polynomial.X
  let J : Ideal B := Ideal.span {z ^ 2}
  have hz3 : z ^ 3 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz2 : z ^ 2 ≠ 0 := by
    rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    intro h
    have hh := Polynomial.natDegree_le_of_dvd h (pow_ne_zero 2 Polynomial.X_ne_zero)
    simp at hh
  have hzero (a : B) (ha : a ∈ J) : z * a = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [← mul_assoc, ← pow_succ', hz3, zero_mul]
  have hmul (a b : B) (ha : a ∈ J) (hb : b ∈ J) : a * b = 0 := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    calc
      z ^ 2 * c * b = z * c * (z * b) := by ring
      _ = 0 := by rw [hzero b hb, mul_zero]
  have hJ : IsNilpotent J := ⟨2, by
    change J ^ 2 = ⊥
    have hzz : (z ^ 2) ^ 2 = 0 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hz3, zero_mul]
    change (Ideal.span {z ^ 2}) ^ 2 = ⊥
    rw [Ideal.span_singleton_pow, hzz, Ideal.span_singleton_zero]⟩
  let q : B →ₐ[k] B ⧸ J := Ideal.Quotient.mkₐ k J
  let v : Fin 3 → B ⧸ J := fun i => if i = 0 then q z else 0
  let e : coord k →ₐ[k] B ⧸ J := MvPolynomial.aeval v
  have he : e (equation k) = 0 := by
    simp only [equation, map_add, map_mul, map_pow, e, MvPolynomial.aeval_X]
    have hq : q (z ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    have hq' : (q z) ^ 2 = 0 := by rw [← map_pow, hq]
    have h1v : v 1 = 0 := by simp [v]
    have h2v : v 2 = 0 := by simp [v]
    rw [h1v, h2v, show v 0 = q z by simp [v], hq']
    exact (zero_add (((0 : B ⧸ J) ^ 2) * 0)).trans (mul_zero ((0 : B ⧸ J) ^ 2))
  let g : singularRing k →ₐ[k] B ⧸ J :=
    Ideal.Quotient.liftₐ (Ideal.span {equation k}) e
      (show Ideal.span {equation k} ≤ RingHom.ker e from
        Ideal.span_le.mpr (by simpa [Set.singleton_subset_iff] using he))
  let l := Algebra.FormallySmooth.lift J hJ g
  let x (i : Fin 3) : singularRing k :=
    Ideal.Quotient.mk (Ideal.span {equation k}) (MvPolynomial.X i)
  have hl (i : Fin 3) : q (l (x i)) = v i := by
    change Ideal.Quotient.mk J (Algebra.FormallySmooth.lift J hJ g (x i)) = v i
    rw [Algebra.FormallySmooth.mk_lift]
    change e (MvPolynomial.X i) = v i
    exact MvPolynomial.aeval_X v i
  have h0 : l (x 0) - z ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (l (x 0) - z) = 0
    simp [hl, v]
  have h1 : l (x 1) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (l (x 1)) = 0
    simp [hl, v]
  have hr : x 0 ^ 2 + x 1 ^ 2 * x 2 = 0 := by
    change Ideal.Quotient.mk (Ideal.span {equation k}) (equation k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h0sq : l (x 0) ^ 2 = z ^ 2 := by
    let a := l (x 0) - z
    have ha : l (x 0) = z + a := by dsimp [a]; ring
    calc
      l (x 0) ^ 2 = z ^ 2 + 2 * (z * a) + a * a := by rw [ha]; ring
      _ = z ^ 2 := by simp [hzero a h0, hmul a a h0 h0]
  have h := congrArg l hr
  simp only [map_add, map_mul, map_pow, map_zero, h0sq, pow_two (l (x 1)),
    hmul _ _ h1 h1, zero_mul, add_zero] at h
  exact hz2 h

private def singularMap (k : Type u) [Field k] :
    Spec (CommRingCat.of (singularRing k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (singularRing k)))

private lemma singularMap_not_smooth (k : Type u) [Field k] : ¬ Smooth (singularMap k) := by
  intro H
  have hh := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp H
  exact singularRing_not_formallySmooth k ((RingHom.smooth_algebraMap.mp hh).1)


private def pointEvaluation (k F : Type u) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (v : Fin (n + 1) → F) :
    MvPolynomial (Fin (n + 1)) k →+* Γ(Spec (CommRingCat.of F), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.comp (eval₂Hom (algebraMap k F) v)

private lemma pointEvaluation_irrelevant (k F : Type u) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (v : Fin (n + 1) → F) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    Ideal.map (pointEvaluation k F v) (HomogeneousIdeal.irrelevant (G k)).toIdeal = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (G k) Nat.one_pos (x_mem k i)))
  simpa [pointEvaluation] using
    (isUnit_iff_ne_zero.mpr hi).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom

private def projectivePoint (k F : Type u) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (v : Fin (n + 1) → F) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    Spec (CommRingCat.of F) ⟶ projective (CommRingCat.of k) n :=
  Proj.fromOfGlobalSections (G k) (pointEvaluation k F v)
    (pointEvaluation_irrelevant k F v i hi)

private lemma projectivePoint_over_base (k F : Type u) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (v : Fin (n + 1) → F) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    projectivePoint k F v i hi ≫ projectiveSpaceToSpec (CommRingCat.of k) n =
      Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
  unfold projectivePoint projectiveSpaceToSpec
  rw [← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  have he : (algebraMap (↥(G k (ι := Fin (n + 1)) 0)) (MvPolynomial (Fin (n + 1)) k)).comp
      ((GradedRing.projZeroRingHom' (G k)).comp C) = C := by
    ext r : 1
    have h := GradedRing.projZeroRingHom'_apply_coe (𝒜 := G k)
      ⟨C r, isHomogeneous_C (Fin (n + 1)) r⟩
    exact congrArg Subtype.val h
  have hcomp : (CommRingCat.ofHom ((GradedRing.projZeroRingHom' (G k)).comp C)) ≫
      CommRingCat.ofHom ((pointEvaluation k F v).comp
        (algebraMap (↥(G k (ι := Fin (n + 1)) 0)) (MvPolynomial (Fin (n + 1)) k))) =
      CommRingCat.ofHom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.comp
        (algebraMap k F)) := by
    apply CommRingCat.hom_ext
    ext r : 1
    have hr := DFunLike.congr_fun he r
    change pointEvaluation k F v ((algebraMap _ _) ((GradedRing.projZeroRingHom' (G k)) (C r))) = _
    simp only [RingHom.comp_apply] at hr
    rw [hr]
    simp only [pointEvaluation, RingHom.comp_apply, eval₂Hom_C]
    rfl
  rw [hcomp]
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k F) ≫
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv) = _
  rw [Spec.map_comp, ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]

private abbrev graphField (k : Type u) [Field k] := FractionRing (MvPolynomial (Fin 2) k)

private def graphVariable (k : Type u) [Field k] (i : Fin 2) : graphField k :=
  algebraMap (MvPolynomial (Fin 2) k) (graphField k) (X i)

private lemma graphVariable_ne_zero (k : Type u) [Field k] (i : Fin 2) :
    graphVariable k i ≠ 0 :=
  by simpa [graphVariable] using
    (IsFractionRing.injective (MvPolynomial (Fin 2) k) (graphField k)).ne
      (X_ne_zero (R := k) (s := i))

private abbrev graphBase (k : Type u) [Field k] :=
  projectivePoint k (graphField k)
    ![graphVariable k 0, graphVariable k 1, 1] (2 : Fin 3) (by simp)

private abbrev graphDirection (k : Type u) [Field k] :=
  projectivePoint k (graphField k)
    ![graphVariable k 1 ^ 2, -(graphVariable k 0 ^ 2)] (0 : Fin 2)
      (by simpa using pow_ne_zero 2 (graphVariable_ne_zero k 1))

private abbrev productSpace (k : Type u) [Field k] :=
  pullback (projectiveSpaceToSpec (CommRingCat.of k) 2)
    (projectiveSpaceToSpec (CommRingCat.of k) 1)

private def rationalGraph (k : Type u) [Field k] :
    Spec (CommRingCat.of (graphField k)) ⟶ productSpace k :=
  pullback.lift (graphBase k) (graphDirection k) (by
    unfold graphBase graphDirection
    exact (projectivePoint_over_base k (graphField k) (n := 2) _ _ _).trans
      (projectivePoint_over_base k (graphField k) (n := 1) _ _ _).symm)

private abbrev incidence (k : Type u) [Field k] : Scheme.{u} := (rationalGraph k).image

private abbrev incidenceInclusion (k : Type u) [Field k] :
    incidence k ⟶ productSpace k := (rationalGraph k).imageι

private abbrev incidenceProjection (k : Type u) [Field k] :
    incidence k ⟶ projective (CommRingCat.of k) 2 :=
  incidenceInclusion k ≫ pullback.fst _ _

private instance rationalGraph_quasiCompact (k : Type u) [Field k] :
    QuasiCompact (rationalGraph k) := by
  let p₂ := projectiveSpaceToSpec (CommRingCat.of k) 2
  let p₁ := projectiveSpaceToSpec (CommRingCat.of k) 1
  let g : productSpace k ⟶ Spec (CommRingCat.of k) := pullback.fst p₂ p₁ ≫ p₂
  letI := (projective_variety (CommRingCat.of k) 1).2.1
  letI := (projective_variety (CommRingCat.of k) 2).2.1
  haveI : IsSeparated g := by dsimp [g]; infer_instance
  exact QuasiCompact.of_comp (rationalGraph k) g

private lemma incidence_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (incidence k) := by
  let g := (rationalGraph k).toImage
  have hd : DenseRange g := (isDominant_iff g).mp inferInstance
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set (incidence k))
  rw [← hd.closure_range, ← Set.image_univ]
  have hh : IsIrreducible (Set.univ : Set (Spec (CommRingCat.of (graphField k)))) :=
    (irreducibleSpace_def _).mp inferInstance
  exact (hh.image g g.continuous.continuousOn).closure

private lemma incidence_reduced (k : Type u) [Field k] : IsReduced (incidence k) := by
  let g := rationalGraph k
  let 𝒰 := g.ker.subschemeCover.openCover
  haveI (U : 𝒰.I₀) : IsReduced (𝒰.X U) := by
    change IsReduced (Spec (CommRingCat.of (Γ(productSpace k, U.1) ⧸ g.ker.ideal U)))
    let φ := (g.app U.1).hom
    have h : g.ker.ideal U = RingHom.ker φ := g.ker_apply U
    rw [h]
    let ψ := Ideal.Quotient.lift (RingHom.ker φ) φ fun _ ha => ha
    have hψ : Function.Injective ψ := by
      intro a b hab
      apply sub_eq_zero.mp
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a - b)
      rw [← hr]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change ψ (Ideal.Quotient.mk _ r) = 0
      rw [hr, map_sub, hab, sub_self]
    letI := isReduced_of_injective ψ hψ
    infer_instance
  exact IsReduced.of_openCover _ 𝒰

private lemma incidence_variety (k : Type u) [Field k] :
    IsVarietyOver (incidenceProjection k ≫ projectiveSpaceToSpec (CommRingCat.of k) 2) := by
  letI := incidence_irreducible k
  letI := incidence_reduced k
  letI : IsIntegral (incidence k) := isIntegral_of_irreducibleSpace_of_isReduced _
  letI : IsClosedImmersion (incidenceInclusion k) := inferInstance
  obtain ⟨_, hs₁, ht₁, hc₁⟩ := projective_variety (CommRingCat.of k) 1
  obtain ⟨_, hs₂, ht₂, hc₂⟩ := projective_variety (CommRingCat.of k) 2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩


private abbrev polynomialChartRing (k : Type u) [Field k] {n : ℕ}
    (i : Fin (n + 1)) := MvPolynomial {j : Fin (n + 1) // j ≠ i} k

private def polynomialChart (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    Spec (CommRingCat.of (polynomialChartRing k i)) ⟶ projective (CommRingCat.of k) n :=
  Spec.map (CommRingCat.ofHom (chartEquiv k i).symm.toRingHom) ≫ Proj.awayι (G k) (X i) (x_mem k i) Nat.one_pos

private instance polynomialChart_open (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    IsOpenImmersion (polynomialChart k i) := by
  unfold polynomialChart
  letI : IsIso (CommRingCat.ofHom (chartEquiv k i).symm.toRingHom) :=
    (chartEquiv k i).symm.toCommRingCatIso.isIso_hom
  infer_instance

private lemma polynomialChart_over_base (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    polynomialChart k i ≫ projectiveSpaceToSpec (CommRingCat.of k) n =
      Spec.map (CommRingCat.ofHom (algebraMap k (polynomialChartRing k i))) := by
  unfold polynomialChart
  rw [Category.assoc]
  rw [show Proj.awayι (G k) (X i) (x_mem k i) Nat.one_pos ≫ _ = _ from
    chart_over_base (CommRingCat.of k) n i, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r : 1
  change (chartEquiv k i).symm (constants k i r) = C r
  apply (chartEquiv k i).injective
  rw [RingEquiv.apply_symm_apply]
  exact (eval₂Hom_C _ _ r).symm

private def rectangle (k : Type u) [Field k] (i : Fin 3) (j : Fin 2) :
    Spec (CommRingCat.of
      (TensorProduct k (polynomialChartRing k i) (polynomialChartRing k j))) ⟶
        productSpace k :=
  (pullbackSpecIso k (polynomialChartRing k i) (polynomialChartRing k j)).inv ≫
    pullback.map _ _ _ _ (polynomialChart k i) (polynomialChart k j) (𝟙 _)
      (by rw [Category.comp_id, polynomialChart_over_base])
      (by rw [Category.comp_id, polynomialChart_over_base])

private instance rectangle_open (k : Type u) [Field k] (i : Fin 3) (j : Fin 2) :
    IsOpenImmersion (rectangle k i j) := by
  unfold rectangle
  letI := MorphismProperty.pullback_map (P := @IsOpenImmersion)
    (polynomialChart_open k i) (polynomialChart_open k j)
    (polynomialChart_over_base k i).symm (polynomialChart_over_base k j).symm
  infer_instance

private lemma graphBase_coordinates (k : Type u) [Field k] (i : Fin 3) :
    (![graphVariable k 0, graphVariable k 1, 1] : Fin 3 → graphField k) i ≠ 0 := by
  fin_cases i <;> simp [graphVariable_ne_zero]

private lemma graphDirection_coordinates (k : Type u) [Field k] (j : Fin 2) :
    (![graphVariable k 1 ^ 2, -(graphVariable k 0 ^ 2)] : Fin 2 → graphField k) j ≠ 0 := by
  fin_cases j <;> simp [pow_ne_zero, graphVariable_ne_zero]


private def coordinateEvaluation (k F : Type u) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (v : Fin (n + 1) → F) (j : Fin (n + 1)) :
    polynomialChartRing k j →ₐ[k] F :=
  aeval (fun i => v i.val / v j)

set_option maxHeartbeats 4000000 in
private lemma point_chart (k F : Type u) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (v : Fin (n + 1) → F) (i j : Fin (n + 1)) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    Spec.map (CommRingCat.ofHom (coordinateEvaluation k F v j).toRingHom) ≫
      polynomialChart k j = projectivePoint k F v i hi := by
  let S := Spec (CommRingCat.of F)
  let φ := pointEvaluation k F v
  let r := X (R := k) j
  let x := φ r
  let U := S.basicOpen x
  have hx : IsUnit x := by
    simpa [x, r, φ, pointEvaluation] using
      (isUnit_iff_ne_zero.mpr hj).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  have hU : U = ⊤ := Scheme.basicOpen_of_isUnit _ hx
  haveI : IsIso U.ι := by
    rw [hU]
    exact (S.topIso).isIso_hom
  let hf := pointEvaluation_irrelevant k F v i hi
  let cv := Proj.openCoverOfMapIrrelevantEqTop (G k) φ hf
  let I : cv.I₀ := ⟨1, r, Nat.one_pos, x_mem k j⟩
  have hglue : U.ι ≫ projectivePoint k F v i hi =
      Proj.toBasicOpenOfGlobalSections (G k) φ (x := x) (rfl : φ r = x)
        Nat.one_pos (x_mem k j) ≫ (Proj.basicOpen (G k) r).ι := by
    dsimp only [projectivePoint, Proj.fromOfGlobalSections]
    exact cv.ι_glueMorphisms _ _ I
  rw [← cancel_epi U.ι, hglue]
  unfold polynomialChart Proj.toBasicOpenOfGlobalSections
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι]
  simp only [← Category.assoc]
  rw [cancel_mono]
  let E := (S.isoOfEq (S.toSpecΓ_preimage_basicOpen x)).inv ≫ S.toSpecΓ ∣_ _ ≫
    (basicOpenIsoSpecAway x).hom
  change U.ι ≫ Spec.map (CommRingCat.ofHom
    (coordinateEvaluation k F v j).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartEquiv k j).symm.toRingHom) =
      E ≫ Spec.map (CommRingCat.ofHom _)
  have hE : E ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (Localization.Away x))) =
      U.ι ≫ S.toSpecΓ := by
    have h₁ := basicOpenIsoSpecAway_hom_SpecMap x
    dsimp only [E]
    rw [Category.assoc, Category.assoc]
    erw [h₁]
    erw [morphismRestrict_ι S.toSpecΓ (show (Spec Γ(S, ⊤)).Opens from PrimeSpectrum.basicOpen x), ← Category.assoc]
    exact congrArg (fun a => a ≫ S.toSpecΓ) (Scheme.isoOfEq_inv_ι _ _)
  let a := (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
  have ha : a x = v j := by simp [a, x, φ, r, pointEvaluation]
  let b := Localization.awayLift a x (by rw [ha]; exact isUnit_iff_ne_zero.mpr hj)
  have hba (t : Γ(S, ⊤)) : b (algebraMap Γ(S, ⊤) (Localization.Away x) t) = a t :=
    IsLocalization.Away.lift_eq x _ t
  have hb : E = U.ι ≫ Spec.map (CommRingCat.ofHom b) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, ⊤) (Localization.Away x)))), hE, Category.assoc, ← Spec.map_comp]
    have hc : b.comp (algebraMap Γ(S, ⊤) (Localization.Away x)) = a := by
      ext t
      exact hba t
    rw [← CommRingCat.ofHom_comp, hc]
    rw [← SpecMap_ΓSpecIso_hom]
    rfl

  let L : Localization.Away r →+* Localization.Away x := IsLocalization.map (M := .powers r) (T := .powers x)
    (Localization.Away x) φ (by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  change U.ι ≫ Spec.map (CommRingCat.ofHom
    (coordinateEvaluation k F v j).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartEquiv k j).symm.toRingHom) =
      E ≫ Spec.map (CommRingCat.ofHom (L.comp (algebraMap (Away (G k) r) (Localization.Away r))))
  rw [hb, Category.assoc, ← Spec.map_comp, ← Spec.map_comp, cancel_epi]
  congr 1
  apply CommRingCat.hom_ext
  let e := chartEquiv k j
  let w := eval₂Hom (algebraMap k F) v
  let c := Localization.awayLift w r (isUnit_iff_ne_zero.mpr (by simpa [w, r] using hj))
  have hc : b.comp L = c := by
    apply IsLocalization.ringHom_ext (.powers r)
    apply RingHom.ext
    intro t
    change b (L (algebraMap (MvPolynomial (Fin (n+1)) k) (Localization.Away r) t)) =
      c (algebraMap (MvPolynomial (Fin (n+1)) k) (Localization.Away r) t)
    dsimp only [L]
    rw [IsLocalization.map_eq, hba]
    change a (φ t) = c (algebraMap _ _ t)
    rw [IsLocalization.Away.lift_eq]
    change a ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (w t)) = w t
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id) (w t)
  have he : (coordinateEvaluation k F v j).toRingHom =
      (c.comp (algebraMap (Away (G k) r) (Localization.Away r))).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change coordinateEvaluation k F v j (C t) = c (algebraMap _ _ (chartIn k j (C t)))
      rw [coordinateEvaluation, aeval_C]
      simp only [chartIn, eval₂Hom_C]
      have hconst : (algebraMap (Away (G k) r) (Localization.Away r)) (constants k j t) =
          (algebraMap (MvPolynomial (Fin (n+1)) k) (Localization.Away r)) (C t) := by
        unfold constants
        rw [RingHom.comp_apply, RingHom.comp_apply, GradedRing.projZeroRingHom'_apply_coe
          (𝒜 := G k) (⟨C t, isHomogeneous_C _ _⟩ : G k 0)]
        rfl
      rw [hconst, IsLocalization.Away.lift_eq]
      simp [w]
    · intro t
      change coordinateEvaluation k F v j (X t) = c (algebraMap _ _ (chartIn k j (X t)))
      rw [coordinateEvaluation, aeval_X]
      rw [show chartIn k j (X t) = ratio k j t.val from MvPolynomial.eval₂_X _ _ _]
      unfold ratio
      rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk]
      have hu : w r * (v j)⁻¹ = 1 := by simpa [w, r] using mul_inv_cancel₀ hj
      change _ = Localization.awayLift w r _ (Localization.mk (X t.val) ⟨r ^ 1, 1, rfl⟩)
      rw [Localization.awayLift_mk w r _ _ hu]
      simp [w, div_eq_mul_inv]
  apply RingHom.ext
  intro z
  have h := DFunLike.congr_fun he (e.symm z)
  change _ = c (algebraMap _ _ (e (e.symm z))) at h
  rw [RingEquiv.apply_symm_apply] at h
  change coordinateEvaluation k F v j (e.symm z) = b (L (algebraMap _ _ z))
  exact h.trans (DFunLike.congr_fun hc (algebraMap _ _ z)).symm

open scoped TensorProduct
set_option maxHeartbeats 1200000 in
open Polynomial in
private lemma linear_primitive {R : Type u} [CommRing R] {a b : R}
    (hab : IsRelPrime a b) : (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro d hd
  have h := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd
  apply hab
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul] using h 1
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul] using h 0

set_option maxHeartbeats 1200000 in
open Polynomial in
private lemma linear_kernel {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (a b : R) (ha : a ≠ 0) (hab : IsRelPrime a b) :
    RingHom.ker (Polynomial.aeval (-(algebraMap R (FractionRing R) b) /
      algebraMap R (FractionRing R) a) : Polynomial R →ₐ[R] FractionRing R) =
      Ideal.span {Polynomial.C a * Polynomial.X + Polynomial.C b} := by
  let F := FractionRing R
  let ϕ : R →+* F := algebraMap R F
  let r : F := -ϕ b / ϕ a
  let p : Polynomial R := Polynomial.C a * Polynomial.X + Polynomial.C b
  change RingHom.ker (Polynomial.aeval r : Polynomial R →ₐ[R] F) = Ideal.span {p}
  have ha' : ϕ a ≠ 0 := by simpa [ϕ] using (IsFractionRing.injective R F).ne ha
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  have hmp : p.map ϕ = Polynomial.C (ϕ a) * (Polynomial.X - Polynomial.C r) := by
    have h : ϕ a * r = -ϕ b := by
      dsimp only [r]
      rw [mul_comm, div_mul_cancel₀ _ ha']
    simp only [p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      mul_sub, ← Polynomial.C_mul, h]
    rw [map_neg, sub_neg_eq_add]
  have hev : (Polynomial.aeval r : Polynomial R →ₐ[R] F) q = (q.map ϕ).eval r := by
    rw [Polynomial.eval_map, Polynomial.aeval_def]
  change _ ↔ (Polynomial.C a * Polynomial.X + Polynomial.C b) ∣ q
  rw [hev, ← IsRoot.def, ← dvd_iff_isRoot]
  have hgauss : p.map ϕ ∣ q.map ϕ ↔ p ∣ q :=
    ((linear_primitive hab).dvd_iff_fraction_map_dvd_fraction_map F).symm
  change _ ↔ p ∣ q
  rw [← hgauss, hmp]
  exact ⟨fun h => (IsUnit.mul_left_dvd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha'))).mpr h,
    fun h => dvd_trans (dvd_mul_left _ _) h⟩

private def asPolynomial (k : Type u) [Field k] :
    coord k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
  (MvPolynomial.renameEquiv k finSuccEquivLast).trans
    (MvPolynomial.optionEquivLeft k (Fin 2))

private lemma asPolynomial_X0 (k : Type u) [Field k] :
    asPolynomial k (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
  change asPolynomial k (MvPolynomial.X (Fin.castSucc (0 : Fin 2))) = _
  simp only [asPolynomial, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finSuccEquivLast_castSucc, MvPolynomial.optionEquivLeft_X_some]

private lemma asPolynomial_X1 (k : Type u) [Field k] :
    asPolynomial k (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) := by
  change asPolynomial k (MvPolynomial.X (Fin.castSucc (1 : Fin 2))) = _
  simp only [asPolynomial, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finSuccEquivLast_castSucc, MvPolynomial.optionEquivLeft_X_some]

private lemma asPolynomial_X2 (k : Type u) [Field k] :
    asPolynomial k (MvPolynomial.X 2) = Polynomial.X := by
  change asPolynomial k (MvPolynomial.X (Fin.last 2)) = _
  simp only [asPolynomial, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finSuccEquivLast_last, MvPolynomial.optionEquivLeft_X_none]

private lemma variable_relPrime (k : Type u) [Field k] :
    IsRelPrime (MvPolynomial.X (R := k) (1 : Fin 2)) (MvPolynomial.X 0) := by
  let e := (MvPolynomial.renameEquiv k (finSuccEquivLast (n := 1))).trans
    (MvPolynomial.optionEquivLeft k (Fin 1))
  have h1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
    change e (MvPolynomial.X (Fin.last 1)) = _
    simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, finSuccEquivLast_last, MvPolynomial.optionEquivLeft_X_none]
  have hp : Prime (MvPolynomial.X (R := k) (1 : Fin 2)) := by
    have h : Prime (e (MvPolynomial.X (1 : Fin 2))) := by
      rw [h1]
      exact Polynomial.prime_X
    exact (MulEquiv.prime_iff e.toMulEquiv).mp h
  apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  let val : Fin 2 → k := ![1, 0]
  have h := map_dvd (MvPolynomial.aeval val) hd
  simp [val] at h

private abbrev chartField (k : Type u) [Field k] := FractionRing (MvPolynomial (Fin 2) k)

private def chartParameter (k : Type u) [Field k] (i : Fin 2) : chartField k :=
  algebraMap (MvPolynomial (Fin 2) k) (chartField k) (MvPolynomial.X i)

private def singularChartEvaluation (k : Type u) [Field k] : coord k →ₐ[k] chartField k :=
  MvPolynomial.aeval ![chartParameter k 0, chartParameter k 1,
    -(chartParameter k 0 ^ 2) / chartParameter k 1 ^ 2]

set_option maxHeartbeats 1200000 in
private lemma singularChartEvaluation_ker (k : Type u) [Field k] :
    RingHom.ker (singularChartEvaluation k) = Ideal.span {equation k} := by
  let F := chartField k
  let R := MvPolynomial (Fin 2) k
  let r : F := -(chartParameter k 0 ^ 2) / chartParameter k 1 ^ 2
  let e := asPolynomial k
  let φ : Polynomial R →ₐ[R] F := Polynomial.aeval r
  have hφ : RingHom.ker φ = Ideal.span {e (equation k)} := by
    have ha : (MvPolynomial.X (R := k) (1 : Fin 2)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero _)
    have hr : IsRelPrime ((MvPolynomial.X (R := k) (1 : Fin 2)) ^ 2)
        ((MvPolynomial.X (0 : Fin 2)) ^ 2) := (variable_relPrime k).pow
    have h := linear_kernel _ _ ha hr
    simpa [φ, r, chartParameter, e, equation, asPolynomial_X0, asPolynomial_X1,
      asPolynomial_X2, add_comm, mul_comm] using h
  have hcomp : (φ.restrictScalars k).comp e.toAlgHom = singularChartEvaluation k := by
    ext i
    fin_cases i <;> simp [φ, r, e, singularChartEvaluation, chartParameter,
      asPolynomial_X0, asPolynomial_X1, asPolynomial_X2, Polynomial.aeval_C] <;> rfl
  ext p
  have heq := DFunLike.congr_fun hcomp p
  change φ (e p) = singularChartEvaluation k p at heq
  rw [RingHom.mem_ker, ← heq, ← RingHom.mem_ker, hφ, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  exact ⟨fun h => by simpa using map_dvd e.symm h, map_dvd e⟩
private lemma affineImageChart {A B : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Spec B ⟶ Y) [QuasiCompact g]
    (a : Spec A ⟶ Y) [IsOpenImmersion a] (φ : A ⟶ B)
    (h : Spec.map φ ≫ a = g) :
    ∃ j : Spec (CommRingCat.of (A ⧸ RingHom.ker φ.hom)) ⟶ g.image, IsOpenImmersion j ∧
      j ≫ g.imageι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))) ≫ a := by
  let W : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let U : Y.affineOpens := ⟨a ''ᵁ W.1, W.2.image_of_isOpenImmersion a⟩
  let e₀ : Spec (CommRingCat.of (Γ(Y, U.1) ⧸ g.ker.ideal U)) ⟶ g.image :=
    g.ker.subschemeCover.openCover.f U
  have hp : IsPullback (Spec.map φ) (𝟙 (Spec B)) a g := by
    refine ⟨⟨by simpa using h⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      rw [← cancel_mono a, Category.assoc, h]
      exact s.condition.symm
    · intro s
      simp
    · intro s m _ hm
      simpa using hm
  have hk := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion g
    (Spec.map φ) (𝟙 _) a hp W
  change _ = Ideal.comap (a.appIso W.1).inv.hom (g.ker.ideal U) at hk
  let d := (a.appIso W.1) ≪≫ Scheme.ΓSpecIso A
  let e := d.commRingCatIsoToRingEquiv
  have hmap : RingHom.ker φ.hom = Ideal.map e.toRingHom (g.ker.ideal U) := by
    have hΓ : RingHom.ker ((Spec.map φ).appTop.hom) =
        Ideal.comap (Scheme.ΓSpecIso A).hom.hom (RingHom.ker φ.hom) := by
      ext x
      simp only [RingHom.mem_ker, Ideal.mem_comap]
      have hx := DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality φ)) x
      change (Scheme.ΓSpecIso B).hom.hom ((Spec.map φ).appTop.hom x) =
        φ.hom ((Scheme.ΓSpecIso A).hom.hom x) at hx
      constructor
      · intro h0
        rw [h0, map_zero] at hx
        exact hx.symm
      · intro h0
        apply (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective
        rw [h0] at hx
        exact hx.trans (map_zero _).symm
    rw [Scheme.Hom.ker_apply] at hk
    change RingHom.ker (Spec.map φ).appTop.hom = _ at hk
    rw [hΓ] at hk
    let l := (a.appIso W.1).commRingCatIsoToRingEquiv
    let m := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
    change Ideal.comap m.toRingHom (RingHom.ker φ.hom) =
      Ideal.comap l.symm.toRingHom (g.ker.ideal U) at hk
    calc
      RingHom.ker φ.hom = Ideal.map m.toRingHom (Ideal.comap m.toRingHom (RingHom.ker φ.hom)) :=
        (Ideal.map_comap_of_surjective m.toRingHom m.surjective _).symm
      _ = Ideal.map m.toRingHom (Ideal.comap l.symm.toRingHom (g.ker.ideal U)) :=
        congrArg (Ideal.map m.toRingHom) hk
      _ = Ideal.map e.toRingHom (g.ker.ideal U) := by
        rw [show Ideal.comap l.symm.toRingHom (g.ker.ideal U) =
          Ideal.map l.toRingHom (g.ker.ideal U) from Ideal.comap_symm l, Ideal.map_map]
        rfl
  let e₁ := Ideal.quotientEquiv (g.ker.ideal U) (RingHom.ker φ.hom) e hmap
  let j₁ := Spec.map (CommRingCat.ofHom e₁.toRingHom)
  letI : IsIso (CommRingCat.ofHom e₁.toRingHom) := e₁.toCommRingCatIso.isIso_hom
  letI : IsIso j₁ := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e₁.toRingHom)))
  letI : IsOpenImmersion e₀ := by
    exact g.ker.subschemeCover.map_prop U
  refine ⟨j₁ ≫ e₀, inferInstance, ?_⟩
  have hpU : a ⁻¹ᵁ U.1 = ⊤ := by
    change a ⁻¹ᵁ (a ''ᵁ ⊤) = ⊤
    simp
  have ha : a = Spec.map d.hom ≫ U.2.isoSpec.inv ≫ U.1.ι := by
    have hn := Scheme.Opens.toSpecΓ_naturality a U.1
    have haapp : (a.appIso W.1).hom =
        a.app U.1 ≫ (Spec A).presheaf.map (eqToHom hpU.symm).op := by
      exact a.appIso_hom W.1
    have hle : W.1 ≤ a ⁻¹ᵁ U.1 := hpU.ge
    have hn' : W.1.toSpecΓ ≫ Spec.map (a.appIso W.1).hom =
        (Spec A).homOfLE hle ≫ a ∣_ U.1 ≫ U.1.toSpecΓ := by
      rw [haapp, Spec.map_comp, ← Category.assoc]
      erw [Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ hle, Category.assoc, hn]
    letI : IsIso W.1.ι := (Spec A).topIso.isIso_hom
    have hd : d.hom = (a.appIso W.1).hom ≫ (Scheme.ΓSpecIso A).hom := rfl
    apply (cancel_epi W.1.ι).mp
    calc
      W.1.ι ≫ a = ((Spec A).homOfLE hle ≫ a ∣_ U.1 ≫ U.1.toSpecΓ) ≫
          U.2.isoSpec.inv ≫ U.1.ι := by
            simp only [Category.assoc, U.2.toSpecΓ_isoSpec_inv_assoc]
            erw [morphismRestrict_ι a U.1, ← Category.assoc, Scheme.homOfLE_ι]
      _ = W.1.toSpecΓ ≫ Spec.map (a.appIso W.1).hom ≫ U.2.isoSpec.inv ≫ U.1.ι := by
            simp only [← hn', Category.assoc]
      _ = W.1.ι ≫ Spec.map d.hom ≫ U.2.isoSpec.inv ≫ U.1.ι := by
            change (⊤ : (Spec A).Opens).toSpecΓ ≫ _ = _
            simp only [hd, Spec.map_comp, Scheme.Opens.toSpecΓ_top,
              SpecMap_ΓSpecIso_hom, Category.assoc]
            rfl
  have heq : CommRingCat.ofHom (Ideal.Quotient.mk (g.ker.ideal U)) ≫
      CommRingCat.ofHom e₁.toRingHom =
      d.hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom)) := by
    apply CommRingCat.hom_ext
    ext x : 1
    exact Ideal.quotientEquiv_mk (g.ker.ideal U) (RingHom.ker φ.hom) e hmap x
  erw [Category.assoc, show e₀ ≫ g.imageι = _ from g.ker.subschemeCover_map_subschemeι U,
    Scheme.IdealSheafData.glueDataObjι]
  conv_rhs => rw [ha]
  change Spec.map (CommRingCat.ofHom e₁.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (g.ker.ideal U))) ≫
        U.2.isoSpec.inv) ≫ U.1.ι = _
  simp only [Category.assoc, ← Spec.map_comp_assoc, heq]


private def rectangleIndices :
    Fin 3 ≃ ({i : Fin 3 // i ≠ 2} ⊕ {j : Fin 2 // j ≠ 0}) := by
  let label : Fin 3 → ({i : Fin 3 // i ≠ 2} ⊕ {j : Fin 2 // j ≠ 0}) :=
    ![Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩, Sum.inr ⟨1, by decide⟩]
  exact Equiv.ofBijective label (by decide)

private def rectangleRingEquiv (k : Type u) [Field k] :
    TensorProduct k (polynomialChartRing k (2 : Fin 3)) (polynomialChartRing k (0 : Fin 2))
      ≃ₐ[k] coord k :=
  (tensorEquivSum k _ _ k).trans (renameEquiv k rectangleIndices.symm)

private def singularRectangle (k : Type u) [Field k] :
    Spec (CommRingCat.of (coord k)) ⟶ productSpace k :=
  Spec.map (CommRingCat.ofHom (rectangleRingEquiv k).toRingHom) ≫ rectangle k 2 0

private instance singularRectangle_open (k : Type u) [Field k] :
    IsOpenImmersion (singularRectangle k) := by
  unfold singularRectangle
  letI : IsIso (CommRingCat.ofHom (rectangleRingEquiv k).toRingHom) :=
    (rectangleRingEquiv k).toRingEquiv.toCommRingCatIso.isIso_hom
  infer_instance

private def baseVariables (k : Type u) [Field k] :
    polynomialChartRing k (2 : Fin 3) →ₐ[k] coord k :=
  aeval (fun j => X j.val)

private def directionVariables (k : Type u) [Field k] :
    polynomialChartRing k (0 : Fin 2) →ₐ[k] coord k :=
  aeval (fun _ => X 2)

private lemma singularRectangle_fst (k : Type u) [Field k] :
    singularRectangle k ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (baseVariables k).toRingHom) ≫ polynomialChart k 2 := by
  simp only [singularRectangle, rectangle, Category.assoc, pullback.lift_fst,
    pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change rectangleRingEquiv k (C r ⊗ₜ[k] 1) = _
    simp [rectangleRingEquiv, baseVariables, algebraMap_eq]
  · intro i
    change rectangleRingEquiv k (X i ⊗ₜ[k] 1) = _
    have hi : rectangleIndices.symm (.inl i) = i.val := by
      apply rectangleIndices.injective
      obtain ⟨i, hi⟩ := i
      rw [Equiv.apply_symm_apply]
      fin_cases i <;> first | rfl | decide | exact (hi rfl).elim
    simp [rectangleRingEquiv, baseVariables, hi]

private lemma singularRectangle_snd (k : Type u) [Field k] :
    singularRectangle k ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (directionVariables k).toRingHom) ≫ polynomialChart k 0 := by
  simp only [singularRectangle, rectangle, Category.assoc, pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change rectangleRingEquiv k (1 ⊗ₜ[k] C r) = _
    simp [rectangleRingEquiv, directionVariables, algebraMap_eq]
  · intro i
    change rectangleRingEquiv k (1 ⊗ₜ[k] X i) = _
    have hi : rectangleIndices.symm (.inr i) = 2 := by
      apply rectangleIndices.injective
      obtain ⟨i, hi⟩ := i
      rw [Equiv.apply_symm_apply]
      fin_cases i <;> first | rfl | decide | exact (hi rfl).elim
    simp [rectangleRingEquiv, directionVariables, hi]

private lemma singularRectangle_graph (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (singularChartEvaluation k).toRingHom) ≫ singularRectangle k =
      rationalGraph k := by
  apply pullback.hom_ext
  · simp only [Category.assoc, singularRectangle_fst, rationalGraph, pullback.lift_fst,
      ← Spec.map_comp_assoc]
    unfold graphBase
    rw [← point_chart k (graphField k) ![graphVariable k 0, graphVariable k 1, 1]
      (2 : Fin 3) (2 : Fin 3) (by simp) (by simp)]
    congr 2
    apply CommRingCat.hom_ext
    change ((singularChartEvaluation k).comp (baseVariables k)).toRingHom = _
    congr 1
    ext i
    obtain ⟨i, hi⟩ := i
    fin_cases i <;> first | exact (hi rfl).elim | simp [baseVariables, singularChartEvaluation, coordinateEvaluation,
      graphVariable, chartParameter] at *
  · simp only [Category.assoc, singularRectangle_snd, rationalGraph, pullback.lift_snd,
      ← Spec.map_comp_assoc]
    unfold graphDirection
    rw [← point_chart k (graphField k) ![graphVariable k 1 ^ 2, -(graphVariable k 0 ^ 2)]
      (0 : Fin 2) (0 : Fin 2)
      (graphDirection_coordinates k 0) (graphDirection_coordinates k 0)]
    congr 2
    apply CommRingCat.hom_ext
    change ((singularChartEvaluation k).comp (directionVariables k)).toRingHom = _
    congr 1
    ext i
    obtain ⟨i, hi⟩ := i
    fin_cases i <;> first | exact (hi rfl).elim | simp [directionVariables, singularChartEvaluation, coordinateEvaluation,
      graphVariable, chartParameter] at *

private abbrev singularQuotientMap (k : Type u) [Field k] :
    Spec (CommRingCat.of (singularRing k)) ⟶ Spec (CommRingCat.of (coord k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {equation k})))

private lemma incidence_singular_chart (k : Type u) [Field k] :
    ∃ j : Spec (CommRingCat.of (singularRing k)) ⟶ incidence k, IsOpenImmersion j ∧
      j ≫ incidenceInclusion k = singularQuotientMap k ≫ singularRectangle k := by
  have h := affineImageChart (rationalGraph k) (singularRectangle k)
    (CommRingCat.ofHom (singularChartEvaluation k).toRingHom) (singularRectangle_graph k)
  rw [show RingHom.ker ((CommRingCat.ofHom (singularChartEvaluation k).toRingHom).hom) =
    Ideal.span {equation k} from singularChartEvaluation_ker k] at h
  exact h

private lemma restrictImage {S U X : Scheme.{u}} (g : S ⟶ X) [QuasiCompact g]
    (b : U ⟶ X) [IsOpenImmersion b] (c : S ⟶ U) (hc : c ≫ b = g) :
    g.imageι.ker.comap b = c.ker := by
  have hp : IsPullback c (𝟙 S) b g := by
    refine ⟨⟨by simpa using hc⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      rw [← cancel_mono b, Category.assoc, hc]
      exact s.condition.symm
    · intro s
      simp
    · intro s m _ hm
      simpa using hm
  change g.ker.subschemeι.ker.comap b = _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion g c (𝟙 _) b hp W).symm

private abbrev baseVector (k : Type u) [Field k] : Fin 3 → graphField k :=
  ![graphVariable k 0, graphVariable k 1, 1]

private abbrev directionVector (k : Type u) [Field k] : Fin 2 → graphField k :=
  ![graphVariable k 1 ^ 2, -(graphVariable k 0 ^ 2)]

private def graphChart (k : Type u) [Field k] (i : Fin 3) :
    Spec (CommRingCat.of (graphField k)) ⟶ Spec (CommRingCat.of (polynomialChartRing k i)) :=
  Spec.map (CommRingCat.ofHom (coordinateEvaluation k (graphField k) (baseVector k) i).toRingHom)

private lemma graphChart_fac (k : Type u) [Field k] (i : Fin 3) :
    graphChart k i ≫ polynomialChart k i = graphBase k :=
  point_chart k (graphField k) (baseVector k) 2 i (graphBase_coordinates k 2)
    (graphBase_coordinates k i)

private lemma graphBase_dominant (k : Type u) [Field k] : IsDominant (graphBase k) := by
  let ι : {j : Fin 3 // j ≠ (2 : Fin 3)} → Fin 2 := fun j => ⟨j.val, by
    have := j.2
    have := j.val.isLt
    omega⟩
  have hι : Function.Injective ι := by
    intro x y h
    exact Subtype.ext (Fin.ext (congrArg (fun j : Fin 2 => j.val) h))
  have h : (coordinateEvaluation k (graphField k) (baseVector k) 2).toRingHom =
      (algebraMap (MvPolynomial (Fin 2) k) (graphField k)).comp (rename ι).toRingHom := by
    have he : coordinateEvaluation k (graphField k) (baseVector k) 2 =
        (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (graphField k)).comp (rename ι) := by
      ext j
      obtain ⟨j, hj⟩ := j
      fin_cases j <;> first | exact (hj rfl).elim | simp [coordinateEvaluation, graphVariable, ι]
    exact congrArg AlgHom.toRingHom he
  have hd : IsDominant (graphChart k 2) := by
    constructor
    change DenseRange (PrimeSpectrum.comap _)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    change RingHom.ker (coordinateEvaluation k (graphField k) (baseVector k) 2).toRingHom ≤ _
    have hi : Function.Injective ((algebraMap (MvPolynomial (Fin 2) k) (graphField k)).comp
        (rename ι).toRingHom) :=
      (IsFractionRing.injective (MvPolynomial (Fin 2) k) (graphField k)).comp
        (rename_injective _ hι)
    rw [h, (RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  rw [← graphChart_fac k 2]
  letI : IrreducibleSpace (projective (CommRingCat.of k) 2) :=
    projective_irreducible _ (ι := Fin 3)
  letI : IsDominant (polynomialChart k (2 : Fin 3)) :=
    ⟨(polynomialChart k (2 : Fin 3)).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  infer_instance

private def otherCoordinate (i : Fin 2) : Fin 2 := 1 - i

private def directionOnGraphChart (k : Type u) [Field k] (i : Fin 2) :
    polynomialChartRing k (otherCoordinate i) →ₐ[k] polynomialChartRing k i.castSucc :=
  aeval (fun _ => -(X ⟨(otherCoordinate i).castSucc, by
    fin_cases i <;> decide⟩ ^ 2))

private def graphSection (k : Type u) [Field k] (i : Fin 2) :
    Spec (CommRingCat.of (polynomialChartRing k i.castSucc)) ⟶
      projective (CommRingCat.of k) 1 :=
  Spec.map (CommRingCat.ofHom (directionOnGraphChart k i).toRingHom) ≫
    polynomialChart k (otherCoordinate i)

private lemma graphSection_over_base (k : Type u) [Field k] (i : Fin 2) :
    graphSection k i ≫ projectiveSpaceToSpec (CommRingCat.of k) 1 =
      polynomialChart k i.castSucc ≫ projectiveSpaceToSpec (CommRingCat.of k) 2 := by
  simp only [graphSection, Category.assoc, polynomialChart_over_base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (directionOnGraphChart k i).comp_algebraMap

private lemma graphSection_fac (k : Type u) [Field k] (i : Fin 2) :
    graphChart k i.castSucc ≫ graphSection k i = graphDirection k := by
  have hp := point_chart k (graphField k) (directionVector k) 0 (otherCoordinate i)
    (graphDirection_coordinates k 0) (graphDirection_coordinates k (otherCoordinate i))
  change _ = projectivePoint k (graphField k) (directionVector k) 0 (graphDirection_coordinates k 0)
  rw [← hp]
  simp only [graphChart, graphSection, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  change ((coordinateEvaluation k (graphField k) (baseVector k) i.castSucc).comp
    (directionOnGraphChart k i)).toRingHom = _
  congr 1
  ext j
  obtain ⟨j, hj⟩ := j
  change (coordinateEvaluation k (graphField k) (baseVector k) i.castSucc)
      (directionOnGraphChart k i (X ⟨j, hj⟩)) =
    coordinateEvaluation k (graphField k) (directionVector k) (otherCoordinate i) (X ⟨j, hj⟩)
  erw [directionOnGraphChart, aeval_X, map_neg, map_pow]
  unfold coordinateEvaluation
  erw [aeval_X, aeval_X]
  fin_cases i <;> fin_cases j <;> first | exact (hj rfl).elim |
    simp [otherCoordinate, graphVariable_ne_zero]
  all_goals field_simp [graphVariable_ne_zero] <;> ring

private lemma incidence_isomorphism_chart (k : Type u) [Field k] (i : Fin 2) :
    ∃ l : Spec (CommRingCat.of (polynomialChartRing k i.castSucc)) ⟶ incidence k,
      IsPullback l (𝟙 _) (incidenceProjection k) (polynomialChart k i.castSucc) := by
  let a := polynomialChart k i.castSucc
  let c := graphChart k i.castSucc
  let p := projectiveSpaceToSpec (CommRingCat.of k) 2
  let q := projectiveSpaceToSpec (CommRingCat.of k) 1
  let d := graphSection k i
  let b : pullback (a ≫ p) q ⟶ productSpace k :=
    pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _) (by
      rw [Category.assoc]
      exact pullback.condition)
  have hb : IsPullback b (pullback.fst _ _) (pullback.fst p q) a := by
    apply IsPullback.flip
    refine IsPullback.of_bot (v₁₁ := b) ?_ ?_ (IsPullback.of_hasPullback p q)
    · rw [show b ≫ pullback.snd p q = pullback.snd (a ≫ p) q from pullback.lift_snd _ _ _]
      exact IsPullback.of_hasPullback (a ≫ p) q
    · exact (pullback.lift_fst _ _ _).symm
  letI : IsOpenImmersion b :=
    MorphismProperty.of_isPullback hb.flip inferInstance
  let γ : Spec (CommRingCat.of (polynomialChartRing k i.castSucc)) ⟶ pullback (a ≫ p) q :=
    pullback.lift (𝟙 _) d ((Category.id_comp _).trans (graphSection_over_base k i).symm)
  letI : IsSeparated q := by
    exact (projective_variety (CommRingCat.of k) 1).2.1
  letI : IsClosedImmersion γ := by
    have e : a ≫ p = d ≫ q := (graphSection_over_base k i).symm
    have he : γ ≫ (pullback.congrHom e rfl).hom =
        pullback.lift (𝟙 _) d (Category.id_comp (d ≫ q)) := by
      apply pullback.hom_ext <;>
        simp only [Category.assoc, pullback.congrHom_hom, pullback.map, γ]
      · erw [pullback.lift_fst, Category.comp_id, pullback.lift_fst, pullback.lift_fst]
      · erw [pullback.lift_snd, Category.comp_id, pullback.lift_snd, pullback.lift_snd]
    have h : IsClosedImmersion (γ ≫ (pullback.congrHom e rfl).hom) := by rw [he]; infer_instance
    exact IsClosedImmersion.of_comp γ (pullback.congrHom e rfl).hom
  have hγ : c ≫ γ ≫ b = rationalGraph k := by
    apply pullback.hom_ext
    · simp only [Category.assoc, b, pullback.lift_fst, pullback.lift_fst_assoc, γ,
        Category.id_comp, rationalGraph]
      exact graphChart_fac k i.castSucc
    · simp only [Category.assoc, b, pullback.lift_snd, γ, rationalGraph]
      exact graphSection_fac k i
  have hker := restrictImage (rationalGraph k) b (c ≫ γ) (by simpa [Category.assoc] using hγ)
  letI : IsDominant (c ≫ a) := by simpa [a, c, graphChart_fac] using graphBase_dominant k
  letI : IsDominant c := IsDominant.of_comp_of_isOpenImmersion c a
  letI := IsSchemeTheoreticallyDominant.of_isDominant c
  rw [Scheme.Hom.ker_comp, c.ker_eq_bot, Scheme.IdealSheafData.map_bot] at hker
  have hle : (incidenceInclusion k).ker ≤ (γ ≫ b).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le, hker]
  let l := IsClosedImmersion.lift (incidenceInclusion k) (γ ≫ b) hle
  have hl : l ≫ incidenceInclusion k = γ ≫ b := IsClosedImmersion.lift_fac _ _ _
  have hpb := isPullback_of_isClosedImmersion γ (incidenceInclusion k) l b hl.symm hker
  refine ⟨l, ?_⟩
  have hp := hpb.flip.paste_vert hb
  have hh : γ ≫ pullback.fst (a ≫ p) q = 𝟙 _ := pullback.lift_fst _ _ _
  erw [hh] at hp
  exact hp
private lemma incidence_singular_over_base (k : Type u) [Field k] :
    ∃ j : Spec (CommRingCat.of (singularRing k)) ⟶ incidence k, IsOpenImmersion j ∧
      j ≫ incidenceProjection k ≫ projectiveSpaceToSpec (CommRingCat.of k) 2 = singularMap k := by
  obtain ⟨j, hj, fac⟩ := incidence_singular_chart k
  refine ⟨j, hj, ?_⟩
  simp only [incidenceProjection, ← Category.assoc, fac]
  simp only [Category.assoc, singularRectangle_fst, polynomialChart_over_base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext x : 1
  change Ideal.Quotient.mk _ ((baseVariables k) (C x)) = _
  rw [baseVariables, aeval_C]
  rfl

private lemma polynomialChart_opensRange (k : Type u) [Field k] {n : ℕ} (i : Fin (n+1)) :
    (polynomialChart k i).opensRange = Proj.basicOpen (G k) (X i) := by
  rw [← Proj.opensRange_awayι (G k) (X i) (x_mem k i) Nat.one_pos]
  unfold polynomialChart
  let r := CommRingCat.ofHom (chartEquiv k i).symm.toRingHom
  letI : IsIso r := (chartEquiv k i).symm.toCommRingCatIso.isIso_hom
  let b := Proj.awayι (G k) (X i) (x_mem k i) Nat.one_pos
  ext x
  change x ∈ Set.range (⇑(Spec.map r ≫ b)) ↔ x ∈ Set.range b
  rw [show (⇑(Spec.map r ≫ b)) = (⇑b) ∘ (⇑(Spec.map r)) from rfl,
    Set.range_comp]
  have hr : Set.range (⇑(Spec.map r)) = Set.univ :=
    Set.range_eq_univ.mpr (Spec.map r).homeomorph.surjective
  rw [hr, Set.image_univ]

private lemma polynomialChart_preimage (k : Type u) [Field k] {n : ℕ}
    (i : Fin (n+1)) (j : {j : Fin (n+1) // j ≠ i}) :
    (polynomialChart k i) ⁻¹ᵁ (polynomialChart k j.val).opensRange =
      PrimeSpectrum.basicOpen (X j) := by
  rw [polynomialChart_opensRange]
  unfold polynomialChart
  change (_ ≫ Proj.awayι (G k) (X i) (x_mem k i) Nat.one_pos) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ (x_mem k i) Nat.one_pos
    (x_mem k j.val) Nat.one_pos, SpecMap_preimage_basicOpen]
  congr 1
  change (chartEquiv k i).symm _ = X j
  apply (chartEquiv k i).injective
  rw [RingEquiv.apply_symm_apply]
  change _ = chartIn k i (X j)
  rw [show chartIn k i (X j) = ratio k i j.val from MvPolynomial.eval₂_X _ _ _]
  simp [HomogeneousLocalization.Away.isLocalizationElem, ratio]

private def exceptionalBase (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶
    projective (CommRingCat.of k) 2 :=
  Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff) ≫ polynomialChart k 2

private lemma exceptionalBase_over_base (k : Type u) [Field k] :
    exceptionalBase k ≫ projectiveSpaceToSpec (CommRingCat.of k) 2 = 𝟙 _ := by
  rw [exceptionalBase, Category.assoc, polynomialChart_over_base, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext x : 1
  change constantCoeff (C x : polynomialChartRing k (2 : Fin 3)) = x
  simp

private lemma exceptionalBase_unique (k : Type u) [Field k] (y : projective (CommRingCat.of k) 2)
    (h : ∀ i : Fin 2, y ∉ (polynomialChart k i.castSucc).opensRange) :
    y = exceptionalBase k (IsLocalRing.closedPoint k) := by
  let U := (standardCover k (ι := Fin 3)).openCover
  have hy : y ∈ (polynomialChart k (2 : Fin 3)).opensRange := by
    have hy₀ := U.covers y
    let i : Fin 3 := U.idx y
    change y ∈ (Proj.awayι (G k) (X i) (x_mem k i) Nat.one_pos).opensRange at hy₀
    rw [Proj.opensRange_awayι, ← polynomialChart_opensRange] at hy₀
    generalize i = j at hy₀
    fin_cases j
    · exact (h 0 hy₀).elim
    · exact (h 1 hy₀).elim
    · exact hy₀
  obtain ⟨x, rfl⟩ := hy
  have hx (j : {j : Fin 3 // j ≠ 2}) : X j ∈ x.asIdeal := by
    by_contra he
    have hm : x ∈ PrimeSpectrum.basicOpen (X j) := (PrimeSpectrum.mem_basicOpen _ _).mpr he
    rw [← polynomialChart_preimage] at hm
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact h 0 hm
    · exact h 1 hm
    · exact hj rfl
  have hk : RingHom.ker (constantCoeff : polynomialChartRing k (2 : Fin 3) →+* k) ≤ x.asIdeal := by
    let π := Ideal.Quotient.mk x.asIdeal
    have he : π = (π.comp C).comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro j
        simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr (hx j)
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π a = 0
    rw [he]
    change π (C (constantCoeff a)) = 0
    rw [RingHom.mem_ker.mp ha, map_zero, map_zero]
  have hmax : (RingHom.ker (constantCoeff : polynomialChartRing k (2 : Fin 3) →+* k)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun r => ⟨C r, by simp⟩)
  have he : RingHom.ker (constantCoeff : polynomialChartRing k (2 : Fin 3) →+* k) = x.asIdeal :=
    hmax.eq_of_le x.isPrime.ne_top hk
  change polynomialChart k 2 x = polynomialChart k 2 (PrimeSpectrum.comap constantCoeff _)
  congr 1
  apply PrimeSpectrum.ext
  change x.asIdeal = Ideal.comap _ (IsLocalRing.maximalIdeal k)
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, he]

private lemma incidence_fiber_of_chart (k : Type u) [Field k]
    (y : projective (CommRingCat.of k) 2) (i : Fin 2)
    (hy : y ∈ (polynomialChart k i.castSucc).opensRange) :
    ∃ e : (incidenceProjection k).fiber y ≅ Spec ((projective (CommRingCat.of k) 2).residueField y),
      e.hom = (incidenceProjection k).fiberToSpecResidueField y := by
  obtain ⟨l, hl⟩ := incidence_isomorphism_chart k i
  let a := polynomialChart k i.castSucc
  let z := (projective (CommRingCat.of k) 2).fromSpecResidueField y
  let r := IsOpenImmersion.lift a z (by simpa [z, Scheme.range_fromSpecResidueField] using hy)
  have hr : r ≫ a = z := IsOpenImmersion.lift_fac _ _ _
  have hp₀ : IsPullback r (𝟙 _) (𝟙 _) r := IsPullback.of_id_snd
  have hp := hp₀.paste_horiz hl
  rw [hr] at hp
  refine ⟨hp.isoPullback.symm, ?_⟩
  apply (cancel_epi hp.isoPullback.hom).mp
  exact hp.isoPullback.hom_inv_id.trans hp.isoPullback_hom_snd.symm

private lemma projective_zero_iso (K : Type u) [Field K] :
    IsIso (projectiveSpaceToSpec (CommRingCat.of K) 0) := by
  let a := polynomialChart K (0 : Fin 1)
  have ha : Function.Surjective a := by
    intro x
    let U := (standardCover K (ι := Fin 1)).openCover
    have hx := U.covers x
    let j : Fin 1 := U.idx x
    change x ∈ Set.range (⇑((standardCover K (ι := Fin 1)).f j)) at hx
    rw [show j = (0 : Fin 1) from Subsingleton.elim _ _] at hx
    change x ∈ (Proj.awayι (G K) (X (0 : Fin 1)) (x_mem K 0) Nat.one_pos).opensRange at hx
    rwa [Proj.opensRange_awayι, ← polynomialChart_opensRange] at hx
  letI : IsOpenImmersion a := polynomialChart_open K 0
  letI : IsIso a := isIso_of_isOpenImmersion_of_opensRange_eq_top a (by
    ext x; exact iff_true_intro (ha x))
  have h₀ : IsEmpty {j : Fin 1 // j ≠ (0 : Fin 1)} :=
    ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  let e := (MvPolynomial.isEmptyAlgEquiv K {j : Fin 1 // j ≠ (0 : Fin 1)}).symm
  have he : e.toRingHom = algebraMap K (polynomialChartRing K (0 : Fin 1)) := by
    ext r : 1
    exact e.commutes r
  letI : IsIso (CommRingCat.ofHom (algebraMap K (polynomialChartRing K (0 : Fin 1)))) :=
    he ▸ e.toRingEquiv.toCommRingCatIso.isIso_hom
  have hc : IsIso (a ≫ projectiveSpaceToSpec (CommRingCat.of K) 0) := by
    rw [show a ≫ _ = _ from polynomialChart_over_base K (0 : Fin 1)]
    infer_instance
  exact IsIso.of_isIso_comp_left a _

private def gradedCoefficients {k F : Type u} [CommRing k] [CommRing F] {ι : Type v}
    (φ : k →+* F) : G k (ι := ι) →+*ᵍ G F (ι := ι) :=
  ⟨MvPolynomial.map φ, fun h => (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp h).map φ)⟩

private lemma gradedCoefficients_X {k F : Type u} [CommRing k] [CommRing F] {ι : Type v}
    (φ : k →+* F) (i : ι) :
    gradedCoefficients φ (X i) = X i :=
  MvPolynomial.map_X φ i

private lemma gradedCoefficients_irrelevant {k F : Type u} [CommRing k] [CommRing F] (ι : Type v)
    (φ : k →+* F) :
    HomogeneousIdeal.irrelevant (G F (ι := ι)) ≤
      (HomogeneousIdeal.irrelevant (G k (ι := ι))).map (gradedCoefficients φ) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  apply (irrelevant_le_X F).trans
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  rw [← gradedCoefficients_X φ j]
  exact Ideal.mem_map_of_mem (gradedCoefficients φ).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (G k) Nat.one_pos (x_mem k j))

private def projectiveCoefficients {k F : Type u} [CommRing k] [CommRing F]
    (φ : k →+* F) (n : ℕ) :
    projective (CommRingCat.of F) n ⟶ projective (CommRingCat.of k) n :=
  Proj.map (gradedCoefficients φ) (gradedCoefficients_irrelevant (Fin (n + 1)) φ)

private def chartConstants {k : Type u} [CommRing k] {ι : Type v} (x : MvPolynomial ι k) :
    k →+* Away (G k) x :=
  (fromZeroRingHom (G k) _).comp ((GradedRing.projZeroRingHom' (G k)).comp C)

private lemma chartConstants_fraction {k : Type u} [CommRing k] {ι : Type v}
    {x : MvPolynomial ι k} (hx : x ∈ G k 1) (r : k) :
    chartConstants x r = Away.mk (G k) hx 0 (C r) (by simpa using isHomogeneous_C ι r) := by
  unfold chartConstants
  rw [RingHom.comp_apply, RingHom.comp_apply,
    GradedRing.projZeroRingHom'_apply_coe (𝒜 := G k) (⟨C r, isHomogeneous_C ι r⟩ : G k 0)]
  rfl

private lemma chartStructure {k : Type u} [CommRing k] {n : ℕ}
    {x : MvPolynomial (Fin (n+1)) k} (hx : x ∈ G k 1) :
    Proj.awayι (G k) x hx Nat.one_pos ≫ projectiveSpaceToSpec (CommRingCat.of k) n =
      Spec.map (CommRingCat.ofHom (chartConstants x)) := by
  change _ ≫ (Proj.toSpecZero (G k) ≫ _) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma projectiveCoefficients_over_base {k F : Type u} [CommRing k] [CommRing F]
    (φ : k →+* F) (n : ℕ) :
    projectiveCoefficients φ n ≫ projectiveSpaceToSpec (CommRingCat.of k) n =
      projectiveSpaceToSpec (CommRingCat.of F) n ≫ Spec.map (CommRingCat.ofHom φ) := by
  let f : G k (ι := Fin (n + 1)) →+*ᵍ G F := gradedCoefficients φ
  let g (i : Fin (n+1)) := f (X i)
  have hg : ∀ i, g i ∈ G F 1 := fun i => f.2 (x_mem k i)
  have hs : (HomogeneousIdeal.irrelevant (G F)).toIdeal ≤ Ideal.span (Set.range g) := by
    rw [show g = X from funext (gradedCoefficients_X φ)]
    exact irrelevant_le_X F
  let U := Proj.affineOpenCoverOfIrrelevantLESpan (G F) g hg (fun _ => Nat.one_pos) hs
  apply U.openCover.hom_ext
  intro i
  change Fin (n+1) at i
  change Proj.awayι (G F) (f (X i)) (hg i) Nat.one_pos ≫
    projectiveCoefficients φ n ≫ projectiveSpaceToSpec (CommRingCat.of k) n =
    Proj.awayι (G F) (f (X i)) (hg i) Nat.one_pos ≫
      projectiveSpaceToSpec (CommRingCat.of F) n ≫ Spec.map (CommRingCat.ofHom φ)
  have hm := Proj.awayι_comp_map f (gradedCoefficients_irrelevant (Fin (n+1)) φ)
    Nat.one_pos (X i) (x_mem k i)
  change _ ≫ projectiveCoefficients φ n = _ at hm
  rw [← Category.assoc, hm, Category.assoc, chartStructure, ← Category.assoc, chartStructure]
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r : 1
  change Away.map f (X i) (chartConstants (X i) r) = chartConstants (f (X i)) (φ r)
  rw [chartConstants_fraction (x_mem k i), chartConstants_fraction (hg i), Away.map_mk]
  have hr : f (C r) = (C (φ r) : MvPolynomial (Fin (n+1)) F) := MvPolynomial.map_C φ r
  congr 1

private lemma projectiveCoefficients_iso {k F : Type u} [CommRing k] [CommRing F]
    (e : k ≃+* F) (n : ℕ) : IsIso (projectiveCoefficients e.toRingHom n) := by
  let f : G k (ι := Fin (n + 1)) →+*ᵍ G F := gradedCoefficients e.toRingHom
  let g : G F (ι := Fin (n + 1)) →+*ᵍ G k := gradedCoefficients e.symm.toRingHom
  have hfg : g.comp f = GradedRingHom.id (G k) := by
    apply GradedRingHom.ext
    intro x
    change MvPolynomial.map e.symm.toRingHom (MvPolynomial.map e.toRingHom x) = x
    rw [MvPolynomial.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ by
      ext x; exact e.symm_apply_apply x, MvPolynomial.map_id]
  have hgf : f.comp g = GradedRingHom.id (G F) := by
    apply GradedRingHom.ext
    intro x
    change MvPolynomial.map e.toRingHom (MvPolynomial.map e.symm.toRingHom x) = x
    rw [MvPolynomial.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ by
      ext x; exact e.apply_symm_apply x, MvPolynomial.map_id]
  have aux (A : Type u) [CommRing A]
      (m : G A (ι := Fin (n+1)) →+*ᵍ G A (ι := Fin (n+1)))
      (hm : HomogeneousIdeal.irrelevant (G A) ≤
        (HomogeneousIdeal.irrelevant (G A)).map m)
      (e : m = GradedRingHom.id (G A)) : Proj.map m hm = 𝟙 _ := by
    subst m
    exact Proj.map_id
  refine ⟨⟨projectiveCoefficients e.symm.toRingHom n, ?_, ?_⟩⟩
  · unfold projectiveCoefficients
    rw [← Proj.map_comp]
    exact aux F _ _ hgf
  · unfold projectiveCoefficients
    rw [← Proj.map_comp]
    exact aux k _ _ hfg
set_option maxHeartbeats 1000000 in
private lemma exceptional_fiber (k : Type u) [Field k] :
    let y := exceptionalBase k (IsLocalRing.closedPoint k)
    ∃ e : (incidenceProjection k).fiber y ≅
      projective ((projective (CommRingCat.of k) 2).residueField y) 1,
      e.hom ≫ projectiveSpaceToSpec ((projective (CommRingCat.of k) 2).residueField y) 1 =
        (incidenceProjection k).fiberToSpecResidueField y := by
  let K := CommRingCat.of k
  let Y := projective K 2
  let y := exceptionalBase k (IsLocalRing.closedPoint k)
  let F := Y.residueField y
  let z := Y.fromSpecResidueField y
  let p := projectiveSpaceToSpec K 2
  let q := projectiveSpaceToSpec K 1
  let f := incidenceProjection k
  let i := incidenceInclusion k
  let d := Y.descResidueField (Scheme.stalkClosedPointTo (exceptionalBase k))
  have hd : Spec.map d ≫ z = exceptionalBase k :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y _
  have hdp : Spec.map d ≫ z ≫ p = 𝟙 _ := by
    rw [← Category.assoc, hd, exceptionalBase_over_base]
  have hdi : Function.Surjective d.hom := by
    have hh : Spec.preimage (z ≫ p) ≫ d = 𝟙 K := by
      apply Spec.map_injective
      rwa [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    intro a
    exact ⟨(Spec.preimage (z ≫ p)).hom a, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) a⟩
  let de : F ≃+* k := RingEquiv.ofBijective d.hom ⟨d.hom.injective, hdi⟩
  letI : IsIso d := de.toCommRingCatIso.isIso_hom
  have hpd : (z ≫ p) ≫ Spec.map d = 𝟙 _ := by
    apply (cancel_epi (Spec.map d)).mp
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (fun t => t ≫ Spec.map d) hdp).trans (Category.id_comp _)
  letI : IsIso (z ≫ p) := ⟨⟨Spec.map d, hpd, hdp⟩⟩
  let b : pullback (z ≫ p) q ⟶ productSpace k :=
    pullback.lift (pullback.fst _ _ ≫ z) (pullback.snd _ _) (by
      rw [Category.assoc]; exact pullback.condition)
  have hb : IsPullback b (pullback.fst _ _) (pullback.fst p q) z := by
    apply IsPullback.flip
    refine IsPullback.of_bot (v₁₁ := b) ?_ ?_ (IsPullback.of_hasPullback p q)
    · rw [show b ≫ pullback.snd p q = pullback.snd (z ≫ p) q from pullback.lift_snd _ _ _]
      exact IsPullback.of_hasPullback (z ≫ p) q
    · exact (pullback.lift_fst _ _ _).symm
  have hz : f.fiberToSpecResidueField y ≫ z = f.fiberι y ≫ i ≫ pullback.fst p q :=
    (pullback.condition (f := f) (g := z)).symm
  let l : f.fiber y ⟶ projective K 1 := f.fiberι y ≫ i ≫ pullback.snd p q
  have hlq : l ≫ q = f.fiberToSpecResidueField y ≫ z ≫ p := by
    rw [← Category.assoc, hz]
    simp only [l, Category.assoc]
    rw [pullback.condition (f := p) (g := q)]
  let w : f.fiber y ⟶ pullback (z ≫ p) q :=
    pullback.lift (f.fiberToSpecResidueField y) l hlq.symm
  have hw : w ≫ b = f.fiberι y ≫ i := by
    apply pullback.hom_ext
    · simpa only [b, w, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc] using hz
    · simp only [b, w, Category.assoc, pullback.lift_snd, l]
      rfl
  have hwp : IsPullback w (f.fiberι y) b i := by
    apply IsPullback.of_right _ hw hb.flip
    rw [show w ≫ pullback.fst (z ≫ p) q = f.fiberToSpecResidueField y from pullback.lift_fst _ _ _]
    exact (IsPullback.of_hasPullback f z).flip
  letI : IsClosedImmersion w := MorphismProperty.of_isPullback hwp.flip inferInstance
  letI : IsClosedImmersion l := by
    rw [show l = w ≫ pullback.snd (z ≫ p) q from (pullback.lift_snd _ _ _).symm]
    infer_instance
  let A := polynomialChartRing k (0 : Fin 2)
  let t : coord k →ₐ[k] A := aeval ![0, 0, X ⟨1, by decide⟩]
  have ht : Ideal.span {equation k} ≤ RingHom.ker t.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change t (equation k) = 0
    simp [t, equation]
  let m : singularRing k →+* A := Ideal.Quotient.lift _ t.toRingHom ht
  obtain ⟨j, hj, hji⟩ := incidence_singular_chart k
  let a := polynomialChart k (0 : Fin 2)
  let c := Spec.map (CommRingCat.ofHom m) ≫ j
  have hji' : j ≫ i = singularQuotientMap k ≫ singularRectangle k := hji
  have hc₁ : c ≫ f = a ≫ q ≫ exceptionalBase k := by
    have hfirst : j ≫ f =
        singularQuotientMap k ≫
          Spec.map (CommRingCat.ofHom (baseVariables k).toRingHom) ≫ polynomialChart k 2 := by
      change j ≫ i ≫ pullback.fst p q = _
      rw [← Category.assoc, hji', Category.assoc, singularRectangle_fst]
    have ha : a ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
      polynomialChart_over_base k (0 : Fin 2)
    change (Spec.map (CommRingCat.ofHom m) ≫ j) ≫ f = _
    rw [Category.assoc, hfirst, ← Category.assoc a q, ha]
    simp only [exceptionalBase, singularQuotientMap, ← Spec.map_comp_assoc]
    apply congrArg (fun g => Spec.map g ≫ polynomialChart k 2)
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change t ((baseVariables k) (C r)) = C (constantCoeff (C r))
      simp [t, baseVariables, A, MvPolynomial.algebraMap_eq]
    · intro r
      change t ((baseVariables k) (X r)) = C (constantCoeff (X r))
      obtain ⟨r, hr⟩ := r
      fin_cases r <;> first | exact (hr rfl).elim | simp [t, baseVariables]
  have hc₂ : c ≫ i ≫ pullback.snd p q = a := by
    have hsnd : j ≫ i ≫ pullback.snd p q =
        singularQuotientMap k ≫
          Spec.map (CommRingCat.ofHom (directionVariables k).toRingHom) ≫ a := by
      rw [← Category.assoc, hji', Category.assoc, singularRectangle_snd]
    change (Spec.map (CommRingCat.ofHom m) ≫ j) ≫ i ≫ pullback.snd p q = _
    rw [Category.assoc, hsnd]
    simp only [singularQuotientMap, ← Spec.map_comp_assoc]
    conv_rhs => rw [← Category.id_comp a, ← Spec.map_id]
    apply congrArg (fun g => Spec.map g ≫ a)
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change t ((directionVariables k) (C r)) = C r
      simp [t, directionVariables, A, MvPolynomial.algebraMap_eq]
    · intro r
      change t ((directionVariables k) (X r)) = X r
      obtain ⟨r, hr⟩ := r
      fin_cases r <;> first | exact (hr rfl).elim | simp [t, directionVariables]
  let lift : Spec (CommRingCat.of A) ⟶ f.fiber y :=
    pullback.lift c (a ≫ q ≫ Spec.map d) (by
      change c ≫ f = (a ≫ q ≫ Spec.map d) ≫ z
      simpa only [Category.assoc, hd] using hc₁)
  have hla : lift ≫ l = a := by
    change lift ≫ f.fiberι y ≫ i ≫ pullback.snd p q = a
    rw [← Category.assoc lift, show lift ≫ f.fiberι y = c from pullback.lift_fst _ _ _]
    exact hc₂
  letI : IrreducibleSpace (projective K 1) := projective_irreducible K (ι := Fin 2)
  have ha : DenseRange a := a.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _
  letI : IsDominant l := ⟨ha.mono (by
    rw [← hla]
    rintro _ ⟨s, rfl⟩
    exact ⟨lift s, rfl⟩)⟩
  letI : Surjective l := surjective_of_isDominant_of_isClosed_range l l.isClosedEmbedding.isClosed_range
  letI : IsIntegral (projective K 1) := projective_integral K 1
  letI : IsIso l := isIso_of_isClosedImmersion_of_surjective l
  letI := projectiveCoefficients_iso de 1
  refine ⟨asIso (l ≫ projectiveCoefficients de.toRingHom 1), ?_⟩
  have hcomp : projectiveCoefficients de.toRingHom 1 ≫ projectiveSpaceToSpec F 1 =
      q ≫ Spec.map d := projectiveCoefficients_over_base de.toRingHom 1
  change (l ≫ projectiveCoefficients de.toRingHom 1) ≫ projectiveSpaceToSpec F 1 =
    f.fiberToSpecResidueField y
  rw [Category.assoc, hcomp, ← Category.assoc, hlq, Category.assoc, Category.assoc,
    ← Category.assoc z p, hpd, Category.comp_id]

private lemma incidence_charts_and_fibers (k : Type u) [Field k] :
    (∃ j : Spec (CommRingCat.of (singularRing k)) ⟶ incidence k, IsOpenImmersion j ∧
      j ≫ incidenceProjection k ≫ projectiveSpaceToSpec (CommRingCat.of k) 2 = singularMap k) ∧
    (∀ y : projective (CommRingCat.of k) 2, ∃ (n : ℕ) (_ : n ≤ 1)
      (e : (incidenceProjection k).fiber y ≅
        projective ((projective (CommRingCat.of k) 2).residueField y) n),
      e.hom ≫ projectiveSpaceToSpec ((projective (CommRingCat.of k) 2).residueField y) n =
        (incidenceProjection k).fiberToSpecResidueField y) := by
  refine ⟨incidence_singular_over_base k, ?_⟩
  intro y
  by_cases h : ∃ i : Fin 2, y ∈ (polynomialChart k i.castSucc).opensRange
  · obtain ⟨i, hi⟩ := h
    obtain ⟨e, he⟩ := incidence_fiber_of_chart k y i hi
    let F := (projective (CommRingCat.of k) 2).residueField y
    haveI : IsIso (projectiveSpaceToSpec F 0) := projective_zero_iso F
    exact ⟨0, by omega, e ≪≫ (asIso (projectiveSpaceToSpec F 0)).symm, by
      change e.hom ≫ inv (projectiveSpaceToSpec F 0) ≫ projectiveSpaceToSpec F 0 = _
      simpa only [IsIso.inv_hom_id, Category.comp_id] using he⟩
  · have hy := exceptionalBase_unique k y (by simpa only [not_exists] using h)
    subst y
    obtain ⟨e, he⟩ := exceptional_fiber k
    exact ⟨1, le_rfl, e, he⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335997.main) := by
  intro hmain
  let k := AlgebraicClosure (ULift ℚ)
  let hk := @hmain k inferInstance inferInstance
  let K := CommRingCat.of k
  let Y := projective K 2
  let pY := projectiveSpaceToSpec K 2
  let f := incidenceProjection k
  have hZ := incidence_variety k
  obtain ⟨⟨j, hj, hjbase⟩, hf⟩ := incidence_charts_and_fibers k
  have hpY : ProjectiveOverField pY := ⟨2, 𝟙 Y, inferInstance, Category.id_comp _⟩
  have hfiber (y : Y) : ConnectedSpace (f.fiber y) ∧
      Smooth (f.fiberToSpecResidueField y) ∧
      ProjectiveOverField (f.fiberToSpecResidueField y) := by
    obtain ⟨n, _, e, he⟩ := hf y
    letI : IrreducibleSpace (projective (Y.residueField y) n) :=
      projective_irreducible (Y.residueField y) (ι := Fin (n + 1))
    refine ⟨e.hom.homeomorph.symm.surjective.connectedSpace e.hom.homeomorph.symm.continuous, ?_, ⟨n, e.hom, inferInstance, he⟩⟩
    rw [← he]
    letI := projective_smooth (Y.residueField y) n
    infer_instance
  have hsurj : Surjective f := by
    constructor
    intro y
    letI := (hfiber y).1
    let x : f.fiber y := Classical.choice inferInstance
    have h : (f.fiberι y) x ∈ f ⁻¹' ({y} : Set Y) := by
      rw [← f.range_fiberι y]
      exact Set.mem_range_self x
    exact ⟨_, Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)⟩
  have hs := hk (f ≫ pY) pY f hZ (projective_variety K 2) rfl hsurj
    (projective_smooth K 2) hpY hfiber
  have hs' : Smooth (j ≫ f ≫ pY) := by infer_instance
  exact singularMap_not_smooth k (hjbase ▸ hs')
