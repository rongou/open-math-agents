import OMAStatements.S_mo_483643

/-
For every natural n with 0 < n, every p : Fin (n + 1) → ℂ, every k with
p k ≠ 0, every j : {i : Fin (n + 1) // i ≠ k}, and every direction
v : {i : Fin (n + 1) // i ≠ k} → ℂ with v j ≠ 0, write L_i for
X i.val - (p i.val / p k) X k and W for D_+(L_j).
The restriction to W of the reduced pencilLine p k v is the scheme fiber
over (v i / v j)_{i ≠ j} of the morphism from W to affine direction space
whose regular coordinates are (L_i / L_j)_{i ≠ j}.
-/

open Algebra MvPolynomial KaehlerDifferential
open scoped BigOperators

universe u

section Retraction

variable {K S ι : Type u} [CommRing K] [CommRing S] [Algebra K S]
  [Algebra (MvPolynomial ι K) S] [IsScalarTower K (MvPolynomial ι K) S]
  [FormallySmooth K S] [Fintype ι] [DecidableEq ι]

-- Coordinate derivations correct a lift over K to a lift over the polynomial base.
private theorem formallySmooth_of_coordinateDerivations
    (D' : ι → Derivation K S S)
    (hD : ∀ i j, D' i (algebraMap (MvPolynomial ι K) S (X j)) = if i = j then 1 else 0) :
    FormallySmooth (MvPolynomial ι K) S := by
  apply FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  letI : Algebra K B := ((algebraMap (MvPolynomial ι K) B).comp (algebraMap K (MvPolynomial ι K))).toAlgebra
  haveI : IsScalarTower K (MvPolynomial ι K) B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨g, hg⟩ := FormallySmooth.comp_surjective K S I hI (f.restrictScalars K)
  letI : Algebra S B := g.toRingHom.toAlgebra
  haveI : IsScalarTower K S B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let p : (MvPolynomial ι K) →ₐ[K] B := IsScalarTower.toAlgHom K (MvPolynomial ι K) B
  let r : (MvPolynomial ι K) →ₐ[K] B := g.comp (IsScalarTower.toAlgHom K (MvPolynomial ι K) S)
  have hpr : (Ideal.Quotient.mkₐ K I).comp p = (Ideal.Quotient.mkₐ K I).comp r := by
    ext i
    change algebraMap B (B ⧸ I) (algebraMap (MvPolynomial ι K) B (X i)) =
      algebraMap B (B ⧸ I) (g (algebraMap (MvPolynomial ι K) S (X i)))
    rw [show algebraMap B (B ⧸ I) (g (algebraMap (MvPolynomial ι K) S (X i))) =
      f (algebraMap (MvPolynomial ι K) S (X i)) from AlgHom.congr_fun hg _]
    exact (f.commutes (X i)).symm
  let diff : (MvPolynomial ι K) →ₗ[K] I := diffToIdealOfQuotientCompEq I p r hpr
  let c (i : ι) : S →ₗ[S] I :=
    ({ toFun := fun s ↦ s • diff (X i)
       map_add' := fun x y ↦ add_smul x y _
       map_smul' := fun x y ↦ mul_smul x y _ })
  let d : Ω[S⁄K] →ₗ[S] I := ∑ i, (c i).comp (D' i).liftKaehlerDifferential
  let δ : Derivation K S I := d.compDer (D K S)
  have hδ (i : ι) : δ (algebraMap (MvPolynomial ι K) S (X i)) = diff (X i) := by
    classical
    change d (D K S (algebraMap (MvPolynomial ι K) S (X i))) = _
    simp [d, c, LinearMap.sum_apply, Derivation.liftKaehlerDifferential_comp_D, hD]
  let l : S →ₐ[K] B := liftOfDerivationToSquareZero I hI δ
  have hl : l.comp (IsScalarTower.toAlgHom K (MvPolynomial ι K) S) = p := by
    ext i
    change l (algebraMap (MvPolynomial ι K) S (X i)) = p (X i)
    rw [liftOfDerivationToSquareZero_apply, hδ]
    change (diff (X i) : B) + r (X i) = p (X i)
    rw [diffToIdealOfQuotientCompEq_apply]
    abel
  refine ⟨{ __ := l, commutes' := fun x ↦ AlgHom.congr_fun hl x }, ?_⟩
  ext x
  change (Ideal.Quotient.mk I) (l x) = f x
  rw [liftOfDerivationToSquareZero_mk_apply]
  exact AlgHom.congr_fun hg x

end Retraction

section ExtendField
variable {K L ι : Type u} [Field K] [Field L] [Algebra K L] [Algebra (MvPolynomial ι K) L]
  [IsScalarTower K (MvPolynomial ι K) L]

-- Separability lets the coordinate derivatives extend across the residue field.
private theorem formallySmooth_field_of_injective [CharZero K] [Algebra.EssFiniteType K L]
    (hinj : Function.Injective (algebraMap (MvPolynomial ι K) L)) : FormallySmooth (MvPolynomial ι K) L := by
  let α : FractionRing (MvPolynomial ι K) →+* L := IsFractionRing.lift (g := algebraMap (MvPolynomial ι K) L) hinj
  letI : Algebra (FractionRing (MvPolynomial ι K)) L := α.toAlgebra
  haveI : IsScalarTower (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) L := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap (MvPolynomial ι K) L a = α (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a)
    simp [α, IsFractionRing.lift_algebraMap]
  haveI : IsScalarTower K (FractionRing (MvPolynomial ι K)) L := IsScalarTower.to₁₃₄ K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) L
  haveI : Algebra.EssFiniteType (FractionRing (MvPolynomial ι K)) L := Algebra.EssFiniteType.of_comp K _ _
  haveI : CharZero (FractionRing (MvPolynomial ι K)) := IsFractionRing.charZero_of_isFractionRing (MvPolynomial ι K)
  haveI : FormallySmooth (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) := FormallySmooth.of_isLocalization (nonZeroDivisors (MvPolynomial ι K))
  exact FormallySmooth.comp (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) L

private theorem extend_coord_to_field [FormallySmooth (MvPolynomial ι K) L]
    (w : ι → L) : ∃ D' : Derivation K L L, ∀ i, D' (algebraMap (MvPolynomial ι K) L (X i)) = w i := by
  let T := TrivSqZeroExt L L
  let ψ : T →ₐ[K] L := TrivSqZeroExt.fstHom K L L
  let φ : (MvPolynomial ι K) →ₐ[K] T := aeval fun i ↦ ⟨algebraMap (MvPolynomial ι K) L (X i), w i⟩
  letI : Algebra (MvPolynomial ι K) T := φ.toRingHom.toAlgebra
  have hφ : ψ.comp φ = IsScalarTower.toAlgHom K (MvPolynomial ι K) L := by
    ext i
    change ψ (φ (X i)) = _
    rw [show φ (X i) = ⟨algebraMap (MvPolynomial ι K) L (X i), w i⟩ from aeval_X _ _]
    rfl
  let ψ' : T →ₐ[(MvPolynomial ι K)] L := { __ := ψ, commutes' := fun x ↦ AlgHom.congr_fun hφ x }
  have hsurj : Function.Surjective ψ' := TrivSqZeroExt.fst_surjective
  have hnil : IsNilpotent (RingHom.ker (ψ' : T →+* L)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq L L⟩
  let s := FormallySmooth.liftOfSurjective (AlgHom.id (MvPolynomial ι K) L) ψ' hsurj hnil
  have hs (x : L) : (s x).fst = x :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id (MvPolynomial ι K) L) ψ' hsurj hnil x
  let D' : Derivation K L L :=
    { toFun := fun x ↦ (s x).snd
      map_add' := by intro x y; rw [map_add]; exact TrivSqZeroExt.snd_add _ _
      map_smul' := by
        intro a x
        change (s (a • x)).snd = a • (s x).snd
        rw [Algebra.smul_def, map_mul]
        have hsa : s (algebraMap K L a) = algebraMap K T a := by
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K) L, s.commutes]
          exact φ.commutes a
        rw [hsa, TrivSqZeroExt.snd_mul]
        rw [TrivSqZeroExt.algebraMap_eq_inl']
        simp [Algebra.smul_def]
      map_one_eq_zero' := by
        change (s 1).snd = 0
        rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := by
        intro x y
        change (s (x * y)).snd = x • (s y).snd + y • (s x).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hs, hs]
        simp [smul_eq_mul, mul_comm] }
  refine ⟨D', fun i ↦ ?_⟩
  change (s (algebraMap (MvPolynomial ι K) L (X i))).snd = w i
  rw [s.commutes]
  change (φ (X i)).snd = w i
  rw [show φ (X i) = ⟨algebraMap (MvPolynomial ι K) L (X i), w i⟩ from aeval_X _ _]
  rfl

end ExtendField

section Local
variable {K S L ι : Type u} [Field K] [CommRing S] [Field L] [IsLocalRing S]
  [Algebra K S] [Algebra (MvPolynomial ι K) S] [IsScalarTower K (MvPolynomial ι K) S]
  [Algebra K L] [Algebra S L] [Algebra (MvPolynomial ι K) L]
  [IsScalarTower K S L] [IsScalarTower K (MvPolynomial ι K) L]
  [IsScalarTower (MvPolynomial ι K) S L] [FormallySmooth K S]
  [Fintype ι] [DecidableEq ι]

private theorem formallySmooth_of_residueField [CharZero K] [Algebra.EssFiniteType K L]
    (hsurj : Function.Surjective (algebraMap S L))
    (hlocal : ∀ s : S, algebraMap S L s ≠ 0 → IsUnit s)
    (hinj : Function.Injective (algebraMap (MvPolynomial ι K) L)) :
    FormallySmooth (MvPolynomial ι K) S := by
  haveI : FormallySmooth (MvPolynomial ι K) L := formallySmooth_field_of_injective hinj
  choose d hd using fun i : ι ↦ extend_coord_to_field (K := K) (L := L)
    (fun j : ι ↦ if i = j then 1 else 0)
  let e (i : ι) : Ω[S⁄K] →ₗ[S] L :=
    ((d i).compAlgebraMap S).liftKaehlerDifferential
  choose h hh using fun i : ι ↦
    Module.projective_lifting_property (Algebra.linearMap S L) (e i) hsurj
  let A : Matrix ι ι S := fun i j ↦ h i (D K S (algebraMap (MvPolynomial ι K) S (X j)))
  have hA : A.map (algebraMap S L) = 1 := by
    ext i j
    change (Algebra.linearMap S L) (h i (D K S (algebraMap (MvPolynomial ι K) S (X j)))) = _
    rw [← LinearMap.comp_apply (Algebra.linearMap S L), hh i]
    simp [e, Derivation.liftKaehlerDifferential_comp_D, Derivation.compAlgebraMap,
      ← IsScalarTower.algebraMap_apply (MvPolynomial ι K) S L, hd, Matrix.one_apply]
  have hunit : IsUnit A.det := hlocal _ (by
    rw [RingHom.map_det]
    change (A.map (algebraMap S L)).det ≠ 0
    rw [hA, Matrix.det_one]
    exact one_ne_zero)
  let m (i : ι) : Ω[S⁄K] →ₗ[S] S := ∑ l, A⁻¹ i l • h l
  apply formallySmooth_of_coordinateDerivations (fun i ↦ (m i).compDer (D K S))
  intro i j
  have hentry : (A⁻¹ * A) i j = (1 : Matrix ι ι S) i j := by
    rw [Matrix.nonsing_inv_mul _ hunit]
  change m i (D K S (algebraMap (MvPolynomial ι K) S (X j))) = _
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simpa only [m, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hentry

end Local

section Generic
variable {K A ι : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [Algebra (MvPolynomial ι K) A] [IsScalarTower K (MvPolynomial ι K) A]
  [FormallySmooth K A] [FiniteType K A] [Finite ι]


private theorem formallySmooth_at_of_comap_bot (q : Ideal A) [q.IsPrime]
    (hq : q.comap (algebraMap (MvPolynomial ι K) A) = ⊥) : IsSmoothAt (MvPolynomial ι K) q := by
  classical
  letI := Fintype.ofFinite ι
  let S := Localization.AtPrime q
  let L := q.ResidueField
  haveI : FormallySmooth A S := FormallySmooth.of_isLocalization q.primeCompl
  haveI : FormallySmooth K S := FormallySmooth.comp K A S
  haveI : EssFiniteType A S := .of_isLocalization S q.primeCompl
  have hsurj : Function.Surjective (algebraMap S L) := IsLocalRing.residue_surjective
  haveI : FiniteType S L := FiniteType.of_surjective (Algebra.ofId S L) hsurj
  haveI : EssFiniteType K S := .comp K A S
  haveI : EssFiniteType K L := .comp K S L
  apply formallySmooth_of_residueField (K := K) hsurj
  · exact fun s hs ↦ (IsLocalRing.residue_ne_zero_iff_isUnit s).mp hs
  · rw [RingHom.injective_iff_ker_eq_bot]
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ι K) A L, ← RingHom.comap_ker, q.ker_algebraMap_residueField]
    exact hq

private theorem generic_smooth_polynomial_base :
    ∃ b : (MvPolynomial ι K), b ≠ 0 ∧ ∀ q : Ideal A, ∀ [q.IsPrime],
      algebraMap (MvPolynomial ι K) A b ∉ q → IsSmoothAt (MvPolynomial ι K) q := by
  classical
  letI : FiniteType (MvPolynomial ι K) A := .of_restrictScalars_finiteType K (MvPolynomial ι K) A
  letI : FinitePresentation (MvPolynomial ι K) A := FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (show IsOpen (smoothLocus (MvPolynomial ι K) A) from isOpen_smoothLocus).isClosed_compl
  by_cases h : ∃ b : (MvPolynomial ι K), b ≠ 0 ∧ algebraMap (MvPolynomial ι K) A b ∈ I
  · obtain ⟨b, hb, hbI⟩ := h
    refine ⟨b, hb, fun q _ hq ↦ ?_⟩
    have hn : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∉ PrimeSpectrum.zeroLocus (I : Set A) :=
      fun hn ↦ hq (hn hbI)
    rw [← hI] at hn
    exact of_not_not hn
  · let M := (nonZeroDivisors (MvPolynomial ι K)).map (algebraMap (MvPolynomial ι K) A)
    have hd : Disjoint (I : Set A) M := Set.disjoint_left.mpr fun y hy hM ↦ by
      obtain ⟨b, hb, rfl⟩ := hM
      exact h ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, hy⟩
    obtain ⟨q, hq, hIq, hdq⟩ := I.exists_le_prime_disjoint M hd
    letI := hq
    have hq0 : q.comap (algebraMap (MvPolynomial ι K) A) = ⊥ := by
      refine le_antisymm (fun b hb ↦ Ideal.mem_bot.mpr ?_) bot_le
      by_contra hne
      exact Set.disjoint_left.mp hdq hb ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩
    have hs : (⟨q, hq⟩ : PrimeSpectrum A) ∈ smoothLocus (MvPolynomial ι K) A :=
      formallySmooth_at_of_comap_bot q hq0
    have hc : (⟨q, hq⟩ : PrimeSpectrum A) ∈ (smoothLocus (MvPolynomial ι K) A)ᶜ := by
      rw [hI]
      exact hIq
    exact (hc hs).elim

end Generic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial OMA.S_mo_483643

private lemma homogenize_for_chart {K ι : Type u} [Field K] [Infinite K] [DecidableEq ι]
    (j : ι) (h : MvPolynomial {i : ι // i ≠ j} K) (hh : h ≠ 0) :
    ∃ (d : ℕ) (g : MvPolynomial ι K), g.IsHomogeneous d ∧ g ≠ 0 ∧
      ∀ v : ι → K, eval v g ≠ 0 →
        v j ≠ 0 ∧ eval (fun i : {i : ι // i ≠ j} ↦ v i / v j) h ≠ 0 := by
  classical
  let d := h.totalDegree
  let term (m : {i : ι // i ≠ j} →₀ ℕ) := X j ^ (d - m.degree) *
    rename Subtype.val (monomial m (coeff m h))
  let H := ∑ m ∈ h.support, term m
  have hdegree (m) (hm : m ∈ h.support) : m.degree ≤ d := by
    simpa only [Finsupp.degree_apply, Finsupp.sum] using le_totalDegree hm
  have hH : H.IsHomogeneous d := by
    apply IsHomogeneous.sum
    intro m hm
    have hx := (isHomogeneous_X K j).pow (d - m.degree)
    have hy : (rename (R := K) Subtype.val (monomial m (coeff m h))).IsHomogeneous m.degree :=
      (isHomogeneous_monomial (d := m) (coeff m h) rfl).rename_isHomogeneous
    simpa only [term, one_mul, Nat.sub_add_cancel (hdegree m hm)] using hx.mul hy
  have hEval (v : ι → K) (hv : v j ≠ 0) :
      eval v H = v j ^ d * eval (fun i : {i : ι // i ≠ j} ↦ v i / v j) h := by
    unfold H
    have he : eval (fun i : {i : ι // i ≠ j} ↦ v i / v j) h =
        ∑ m ∈ h.support, eval (fun i : {i : ι // i ≠ j} ↦ v i / v j)
          (monomial m (coeff m h)) := by
      rw [← map_sum, h.support_sum_monomial_coeff]
    rw [map_sum, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [term, map_mul, map_pow, eval_X, eval_rename, eval_monomial,
      Function.comp_apply, Finsupp.prod, div_pow, Finset.prod_div_distrib]
    rw [Finset.prod_pow_eq_pow_sum]
    have hpow : v j ^ d = v j ^ (d - m.degree) * v j ^ m.degree := by
      rw [← pow_add, Nat.sub_add_cancel (hdegree m hm)]
    change v j ^ (d - m.degree) * (coeff m h * ∏ i ∈ m.support, v i ^ m i) =
      v j ^ d * (coeff m h * ((∏ i ∈ m.support, v i ^ m i) / v j ^ m.degree))
    rw [hpow]
    field_simp
    <;> ring
  have hHne : H ≠ 0 := by
    intro hzero
    apply hh
    apply MvPolynomial.funext
    intro w
    let v (i : ι) : K := if hi : i = j then 1 else w ⟨i, hi⟩
    have hv : v j = 1 := by simp [v]
    have hw : (fun i : {i : ι // i ≠ j} ↦ v i / v j) = w := by
      funext i
      simp [v, i.property]
    have he := hEval v (hv.trans_ne one_ne_zero)
    rw [hw, hzero, hv, map_zero, one_pow, one_mul] at he
    exact he.symm
  refine ⟨1 + d, X j * H, (isHomogeneous_X K j).mul hH, mul_ne_zero (X_ne_zero _) hHne, ?_⟩
  intro v hv
  rw [map_mul, eval_X] at hv
  have hvj : v j ≠ 0 := left_ne_zero_of_mul hv
  rw [hEval v hvj] at hv
  exact ⟨hvj, right_ne_zero_of_mul (right_ne_zero_of_mul hv)⟩

private lemma polynomial_relativeDimension (K ι : Type u) [Field K] [Fintype ι] :
    IsStandardSmoothOfRelativeDimension (Fintype.card ι) K (MvPolynomial ι K) := by
  let S := MvPolynomial ι K
  let b := mvPolynomialBasis K ι
  haveI : Subsingleton (H1Cotangent K S) :=
    ((formallySmooth_iff K S).mp inferInstance).2
  haveI : IsStandardSmooth K S := IsStandardSmooth.of_basis_kaehlerDifferential b (by
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, (mvPolynomialBasis_apply K ι i).symm⟩)
  apply (IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth _).mpr
  rw [rank_eq_card_basis b]

private lemma relativeDimension_subtract (K R S : Type u)
    [CommRing K] [CommRing R] [CommRing S] [Nontrivial S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] (a b : ℕ)
    [IsStandardSmoothOfRelativeDimension a K R] [IsStandardSmoothOfRelativeDimension b K S]
    [IsStandardSmooth R S] :
    IsStandardSmoothOfRelativeDimension (b - a) R S := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := IsStandardSmooth.out (R := R) (S := S)
  let m := P.dimension
  haveI : IsStandardSmoothOfRelativeDimension m R S := P.isStandardSmoothOfRelativeDimension rfl
  haveI : IsStandardSmoothOfRelativeDimension (m + a) K S :=
    IsStandardSmoothOfRelativeDimension.trans a m K R S
  have h : (b : Cardinal) = (m + a : ℕ) :=
    (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := K) (S := S) b).symm.trans
    (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := K) (S := S) (m + a))
  have hn : b = m + a := Nat.cast_injective (R := Cardinal) h
  simpa only [hn, Nat.add_sub_cancel] using
    (inferInstance : IsStandardSmoothOfRelativeDimension m R S)

private lemma relativeDimension_spec (K R S : Type u)
    [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] (a b : ℕ)
    [IsStandardSmoothOfRelativeDimension a K R] [IsStandardSmoothOfRelativeDimension b K S]
    [Smooth R S] :
    SmoothOfRelativeDimension (b - a) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  classical
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (b - a))).mpr
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (b - a)) (algebraMap R S)
  apply (RingHom.locally_iff_span_eq_top _).mpr
  rw [Ideal.eq_top_iff_one]
  by_contra h
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ (fun ht ↦ h ((Ideal.eq_top_iff_one _).mp ht))
  haveI : q.IsPrime := hq.isPrime
  haveI : FormallySmooth S (Localization.AtPrime q) := .of_isLocalization q.primeCompl
  haveI : IsSmoothAt R q := FormallySmooth.comp R S _
  obtain ⟨g, hg, hstd⟩ :=
    IsSmoothAt.exists_notMem_isStandardSmooth R q
  let T := Localization.Away g
  letI : IsStandardSmooth R T := hstd
  have hqT : (q.map (algebraMap S T)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers g) T q hq.isPrime
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hg)
  haveI : Nontrivial T := nontrivial_of_ne (0 : T) 1 (fun hz ↦
    hqT.ne_top ((Ideal.eq_top_iff_one _).mpr (hz ▸ zero_mem _)))
  haveI : IsStandardSmoothOfRelativeDimension 0 S T :=
    IsStandardSmoothOfRelativeDimension.localization_away g
  haveI : IsStandardSmoothOfRelativeDimension b K T := by
    rw [← zero_add b]
    exact IsStandardSmoothOfRelativeDimension.trans b 0 K S T
  have hrel := relativeDimension_subtract K R T a b
  have hmem : g ∈ {g : S | RingHom.IsStandardSmoothOfRelativeDimension (b - a)
      ((algebraMap S (Localization.Away g)).comp (algebraMap R S))} := by
    rw [Set.mem_setOf_eq, ← IsScalarTower.algebraMap_eq R S T,
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact hrel
  exact hg (hle (Ideal.subset_span hmem))

private lemma generic_smooth_relative_chart
    (K ι A : Type u) [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra K A] [FiniteType K A]
    [Algebra (MvPolynomial ι K) A] [IsScalarTower K (MvPolynomial ι K) A]
    (n : ℕ) [IsStandardSmoothOfRelativeDimension n K A] :
    ∃ b : MvPolynomial ι K, b ≠ 0 ∧
      SmoothOfRelativeDimension (n - Fintype.card ι) (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι K) (Localization.Away (algebraMap (MvPolynomial ι K) A b))))) := by
  let R := MvPolynomial ι K
  letI : FiniteType R A := .of_restrictScalars_finiteType K R A
  letI : FinitePresentation R A := FinitePresentation.of_finiteType.mp inferInstance
  haveI : IsStandardSmooth K A := IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  haveI : FormallySmooth K A := inferInstance
  obtain ⟨b, hb, h⟩ := generic_smooth_polynomial_base (K := K) (A := A) (ι := ι)
  let T := Localization.Away (algebraMap R A b)
  haveI : Smooth R T := (basicOpen_subset_smoothLocus_iff_smooth (R := R) (A := A)).mp
    (fun q hq ↦ h q.asIdeal hq)
  haveI : IsStandardSmoothOfRelativeDimension (Fintype.card ι) K R :=
    polynomial_relativeDimension K ι
  haveI : IsStandardSmoothOfRelativeDimension 0 A T :=
    IsStandardSmoothOfRelativeDimension.localization_away (algebraMap R A b)
  haveI : IsStandardSmoothOfRelativeDimension n K T := by
    simpa only [zero_add] using IsStandardSmoothOfRelativeDimension.trans n 0 K A T
  exact ⟨b, hb, relativeDimension_spec K R T (Fintype.card ι) n⟩


section GenericFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra MvPolynomial

private lemma smooth_fiber_of_localization {R A K : Type u} [CommRing R] [CommRing A] [Field K]
    [Algebra R A] (b : R) (w : R →+* K) (hb : w b ≠ 0) (d : ℕ)
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (algebraMap R A b)))))) :
    SmoothOfRelativeDimension d (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom w))) := by
  let T := Localization.Away (algebraMap R A b)
  let i := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let t := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let g := Spec.map (CommRingCat.ofHom w)
  let q := pullback.fst t g
  haveI : IsOpenImmersion i := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of A) (algebraMap R A b)
  have H := (IsPullback.of_hasPullback q i).flip.paste_vert (IsPullback.of_hasPullback t g)
  have hi : i ≫ t = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [← Spec.map_comp]
    congr 1

  have hs := (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
    H (hi.symm ▸ h)
  let a := pullback.fst q i
  haveI : IsIso a := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    change (pullback.fst q i).opensRange = ⊤
    rw [Scheme.Hom.opensRange_pullbackFst]
    refine top_le_iff.mp fun z _ ↦ ?_
    have hz : t (q z) = g (pullback.snd t g z) := congrArg (fun m : pullback t g ⟶ Spec (CommRingCat.of R) ↦ m z) pullback.condition
    have hgo (y : ↥(Spec (CommRingCat.of K))) :
        g y ∈ PrimeSpectrum.basicOpen b := by
      change w b ∉ (show PrimeSpectrum K from y).asIdeal
      have he : (show PrimeSpectrum K from y) = ⊥ := Subsingleton.elim _ _
      rw [he]
      exact hb
    have Hpre : t ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (CommRingCat.of R)).Opens) =
        i.opensRange := by
      rw [show i.opensRange = _ from Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) (algebraMap R A b)]
      exact PrimeSpectrum.comap_basicOpen _ _
    have hzo : t (q z) ∈ PrimeSpectrum.basicOpen b := by rw [hz]; exact hgo _
    rw [← Hpre]
    exact hzo
  letI : SmoothOfRelativeDimension d (a ≫ pullback.snd t g) := hs
  have hs' : SmoothOfRelativeDimension (0 + d) (inv a ≫ a ≫ pullback.snd t g) := inferInstance
  simpa only [zero_add, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hs'

end GenericFibers

section GenericFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra MvPolynomial

private lemma standardSmooth_open_over_field {K : Type u} [Field K] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n s] (x : X) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V), x ∈ V ∧
      RingHom.IsStandardSmoothOfRelativeDimension n (Spec.preimage (hV.fromSpec ≫ s)).hom := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := s) x
  have htop : U = ⊤ := top_le_iff.mp fun y _ ↦
    (show y = s x from Subsingleton.elim (α := PrimeSpectrum K) _ _) ▸ e hx
  subst U
  refine ⟨V, hV, hx, ?_⟩
  have hcomp := hU.SpecMap_appLE_fromSpec s hV e
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hcomp
  rw [← hcomp, Spec.preimage_map]
  let E := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  change RingHom.IsStandardSmoothOfRelativeDimension n ((s.appLE ⊤ V e).hom.comp E.toRingHom)
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ E hs

private lemma good_fibers_on_compact {K ι : Type u} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {X : Scheme.{u}} [CompactSpace X]
    (s : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n s]
    (t : X ⟶ Spec (CommRingCat.of (MvPolynomial ι K)))
    (ht : t ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial ι K))) = s) :
    ∃ b : MvPolynomial ι K, b ≠ 0 ∧ ∀ w : ι → K, eval w b ≠ 0 →
      SmoothOfRelativeDimension (n - Fintype.card ι)
        (pullback.snd t (Spec.map (CommRingCat.ofHom (eval w)))) := by
  classical
  let R := MvPolynomial ι K
  choose V hV hm hs using standardSmooth_open_over_field s n
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (V x : Set X)) (fun x ↦ (V x).2)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hm x⟩)
  let A (x : X) : CommRingCat := Γ(X, V x)
  let j (x : X) : Spec (A x) ⟶ X := (hV x).fromSpec
  have hi (x : X) : IsOpenImmersion (j x) := inferInstanceAs (IsOpenImmersion (hV x).fromSpec)
  let r (x : X) := Spec.preimage (j x ≫ t)
  let a (x : X) := Spec.preimage (j x ≫ s)
  letI (x : X) : Algebra R (A x) := (r x).hom.toAlgebra
  letI (x : X) : Algebra K (A x) := (a x).hom.toAlgebra
  haveI (x : X) : IsScalarTower K R (A x) := by
    apply IsScalarTower.of_algebraMap_eq'
    change (a x).hom = (r x).hom.comp (algebraMap K R)
    have H : a x = CommRingCat.ofHom (algebraMap K R) ≫ r x := by
      dsimp [a, r]
      rw [← Spec.preimage_map (CommRingCat.ofHom (algebraMap K R)), ← Spec.preimage_comp,
        Category.assoc, ht]
    exact congrArg CommRingCat.Hom.hom H
  have hstd (x : X) : IsStandardSmoothOfRelativeDimension n K (A x) := hs x
  have hgood (x : X) : ∃ b : R, b ≠ 0 ∧ ∀ w : ι → K, eval w b ≠ 0 →
      SmoothOfRelativeDimension (n - Fintype.card ι)
        (pullback.snd (j x ≫ t) (Spec.map (CommRingCat.ofHom (eval w)))) := by
    letI : IsStandardSmoothOfRelativeDimension n K (A x) := hstd x
    letI : IsStandardSmooth K (A x) := IsStandardSmoothOfRelativeDimension.isStandardSmooth n
    haveI : FiniteType K (A x) := inferInstance
    obtain ⟨b, hb, h⟩ := generic_smooth_relative_chart K ι (A x) n
    refine ⟨b, hb, fun w hw ↦ ?_⟩
    have H := smooth_fiber_of_localization b (eval w) hw (n - Fintype.card ι) h
    change SmoothOfRelativeDimension _ (pullback.snd (Spec.map (r x)) _) at H
    have Hr : Spec.map (r x) = j x ≫ t := Spec.map_preimage _
    rwa [Hr] at H
  choose b hb hf using hgood
  let B := ∏ x ∈ F, b x
  refine ⟨B, Finset.prod_ne_zero_iff.mpr fun x _ ↦ hb x, ?_⟩
  intro w hw
  let g := Spec.map (CommRingCat.ofHom (eval w))
  let Y := pullback t g
  let q := pullback.fst t g
  let d := n - Fintype.card ι
  letI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  let W (x : F) : Y.Opens := q ⁻¹ᵁ V x
  have hcover : iSup W = ⊤ := by
    refine top_le_iff.mp fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ (q z)))
    obtain ⟨hxF, hx⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x, hxF⟩, hx⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension d)
    (f := pullback.snd t g) W hcover
  intro x
  letI : IsOpenImmersion (j x) := hi x
  let Z := pullback (j x ≫ t) g
  let l : Z ⟶ Y := pullback.lift (pullback.fst _ _ ≫ j x) (pullback.snd _ _) (by simp [pullback.condition])
  have Houter : IsPullback (pullback.fst (j x ≫ t) g) (l ≫ pullback.snd t g)
      (j x ≫ t) g := by
    simpa only [l, pullback.lift_snd] using IsPullback.of_hasPullback (j x ≫ t) g
  have H : IsPullback (pullback.fst (j x ≫ t) g) l (j x) q :=
    IsPullback.of_bot Houter (Eq.symm (pullback.lift_fst ..)) (IsPullback.of_hasPullback t g)
  haveI : IsOpenImmersion l := MorphismProperty.IsStableUnderBaseChange.of_isPullback H (hi x)
  have hW : l.opensRange = W x := by
    apply SetLike.coe_injective
    change Set.range l = _
    have E : Set.range (H.isoPullback.inv ≫ l) = Set.range l :=
      congrArg SetLike.coe (Scheme.Hom.opensRange_comp_of_isIso H.isoPullback.inv l)
    rw [← E, H.isoPullback_inv_snd, IsOpenImmersion.range_pullbackSnd]
    exact congrArg (fun U : X.Opens ↦ (q ⁻¹ᵁ U : Set Y)) (hV x).opensRange_fromSpec
  have hrange : Set.range (W x).ι = Set.range l :=
    congrArg SetLike.coe ((W x).opensRange_ι.trans hW.symm)
  let e := IsOpenImmersion.isoOfRangeEq (W x).ι l hrange
  have he : e.hom ≫ l = (W x).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hnonzero : eval w (b x) ≠ 0 := by
    have H : (∏ y ∈ F, eval w (b y)) ≠ 0 := by
      change (eval w) (∏ y ∈ F, b y) ≠ 0 at hw
      rwa [map_prod] at hw
    exact Finset.prod_ne_zero_iff.mp H x x.property
  haveI : SmoothOfRelativeDimension d (pullback.snd (j x ≫ t) g) := hf x w hnonzero
  rw [← he, Category.assoc, show l ≫ pullback.snd t g = pullback.snd (j x ≫ t) g from pullback.lift_snd ..]
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + d) (e.hom ≫ pullback.snd (j x ≫ t) g))

end GenericFibers

noncomputable local instance projGrading (ι : Type) :
    GradedAlgebra (homogeneousSubmodule ι ℂ) := MvPolynomial.gradedAlgebra

private noncomputable def pointEval {ι : Type} (p : ι → ℂ) :
    homogeneousSubmodule ι ℂ →+*ᵍ homogeneousSubmodule Unit ℂ :=
  { __ := (aeval fun i ↦ C (p i) * X ()).toRingHom
    map_mem := fun h ↦ by
      rename_i d x
      change ((aeval (fun i ↦ C (p i) * X ())) x).IsHomogeneous d
      simpa only [one_mul] using
        (show (_ : MvPolynomial ι ℂ).IsHomogeneous _ from h).aeval
          (fun i ↦ C (p i) * X ()) (fun i ↦ isHomogeneous_C_mul_X (p i) ()) }

private lemma pointEval_X {ι : Type} (p : ι → ℂ) (i : ι) :
    pointEval p (X i) = C (p i) * X () := aeval_X _ _

private lemma pointEval_C {ι : Type} (p : ι → ℂ) (c : ℂ) :
    pointEval p (C c) = C c := aeval_C _ _

private lemma pointEval_linear {ι : Type} (p : ι → ℂ) {g : MvPolynomial ι ℂ}
    (hg : g.IsHomogeneous 1) : pointEval p g = C (eval p g) * X () := by
  have hm : g ∈ homogeneousSubmodule ι ℂ 1 := hg
  clear hg
  rw [homogeneousSubmodule_one_eq_span_X] at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [pointEval_X, eval_X]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_mul, hx, hy]
  | smul c x _ hx =>
    simp only [smul_eq_C_mul, map_mul, eval_C, pointEval_C, hx, mul_assoc]

private noncomputable def vectorPoint {ι : Type} (p : ι → ℂ) {k : ι} (hp : p k ≠ 0) :
    ProjectiveSpace ι :=
  { asHomogeneousIdeal := (⊥ : HomogeneousIdeal (homogeneousSubmodule Unit ℂ)).comap (pointEval p)
    isPrime := Ideal.isPrime_bot.comap (pointEval p)
    not_irrelevant_le := fun h ↦ by
      have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι ℂ)
        (by decide : 0 < 1) (isHomogeneous_X ℂ k))
      change pointEval p (X k) ∈
        (⊥ : HomogeneousIdeal (homogeneousSubmodule Unit ℂ)) at hx
      exact (mul_ne_zero (C_ne_zero.mpr hp) (X_ne_zero (R := ℂ) ())) (by simpa only [pointEval_X] using (show pointEval p (X k) = 0 from hx)) }

private lemma vectorPoint_mem (n : ℕ) (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (hp : p k ≠ 0) (v : {i : Fin (n + 1) // i ≠ k} → ℂ) :
    vectorPoint p hp ∈ (linearLocus {p, liftDirection k v} : Set (ProjectiveSpace (Fin (n + 1)))) := by
  intro g hg
  change pointEval p g ∈ (⊥ : HomogeneousIdeal (homogeneousSubmodule Unit ℂ))
  rw [pointEval_linear p hg.1, hg.2 p (by simp)]
  simp

private lemma pencilPullback_nonempty {n : ℕ}
    {f : ProjectiveSpace (Fin (n + 1)) ⟶ ProjectiveSpace (Fin (n + 1))}
    (hf : Function.Surjective f) (p : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hp : p k ≠ 0)
    (v : {i : Fin (n + 1) // i ≠ k} → ℂ) :
    Nonempty (↑(pullback f (pencilLine p k v).subschemeι) : Type) := by
  obtain ⟨x, hx⟩ := hf (vectorPoint p hp)
  have hy : vectorPoint p hp ∈ Set.range (pencilLine p k v).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    change vectorPoint p hp ∈ (Scheme.IdealSheafData.vanishingIdeal
      (linearLocus {p, liftDirection k v})).support
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact vectorPoint_mem n p k hp v
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := (pencilLine p k v).subschemeι) x y (hx.trans hy.symm)
  exact ⟨z⟩

private noncomputable def centeredCoord {n : ℕ} (p : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (i : {i : Fin (n + 1) // i ≠ k}) : MvPolynomial (Fin (n + 1)) ℂ :=
  X i.val - C (p i.val / p k) * X k

private lemma centeredCoord_hom {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ k}) : (centeredCoord p k i).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ i.val).sub (isHomogeneous_C_mul_X (p i.val / p k) k)

private lemma centeredCoord_eval_p {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (hp : p k ≠ 0) (i : {i : Fin (n + 1) // i ≠ k}) :
    eval p (centeredCoord p k i) = 0 := by
  simp [centeredCoord, div_mul_cancel₀ _ hp]

private lemma centeredCoord_eval_v {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (v : {i : Fin (n + 1) // i ≠ k} → ℂ) (i : {i : Fin (n + 1) // i ≠ k}) :
    eval (liftDirection k v) (centeredCoord p k i) = v i := by
  simp [centeredCoord, liftDirection, i.property]

private lemma eval_one_decomposition {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : MvPolynomial ι ℂ) (hg : g.IsHomogeneous 1) :
    g = ∑ i, C (coeff (Finsupp.single i 1) g) * X i := by
  have hm : g ∈ homogeneousSubmodule ι ℂ 1 := hg
  clear hg
  rw [homogeneousSubmodule_one_eq_span_X] at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Finset.sum_eq_single i]
    · simp [coeff_X]
    · intro j _ hji
      simp [coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), hji, Ne.symm hji]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp_rw [coeff_add, map_add, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | smul c x _ hx =>
    simp_rw [coeff_smul, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    rw [← hx, smul_eq_C_mul]

private lemma linear_combination_centered {n : ℕ} (p : Fin (n + 1) → ℂ)
    (k : Fin (n + 1)) (hp : p k ≠ 0) (g : MvPolynomial (Fin (n + 1)) ℂ)
    (hg : g.IsHomogeneous 1) (hgp : eval p g = 0) :
    g = ∑ i : {i : Fin (n + 1) // i ≠ k}, C (coeff (Finsupp.single i.val 1) g) *
      centeredCoord p k i := by
  classical
  let a (i : Fin (n + 1)) := coeff (Finsupp.single i 1) g
  have hsplit : g = C (a k) * X k + ∑ i : {i : Fin (n + 1) // i ≠ k}, C (a i.val) * X i.val := by
    calc
      g = ∑ i, C (a i) * X i := eval_one_decomposition g hg
      _ = _ := by
        rw [← Finset.sum_erase_add _ (fun i ↦ C (a i) * X i) (Finset.mem_univ k),
          add_comm (C (a k) * X k)]
        congr 1
        exact Finset.sum_subtype _ (by simp) _
  have hs : a k * p k + ∑ i : {i : Fin (n + 1) // i ≠ k}, a i.val * p i.val = 0 := by
    have he := congrArg (eval p) hsplit
    simpa [hgp, eq_comm] using he
  have ha : a k = -(∑ i : {i : Fin (n + 1) // i ≠ k}, a i.val * p i.val) / p k :=
    (eq_div_iff hp).mpr (eq_neg_of_add_eq_zero_left hs)
  calc
    g = _ := hsplit
    _ = ∑ i : {i : Fin (n + 1) // i ≠ k}, C (a i.val) * centeredCoord p k i := by
      rw [ha, neg_div, Finset.sum_div, map_neg, neg_mul, neg_add_eq_sub]
      simp only [centeredCoord, mul_sub_left_distrib, Finset.sum_sub_distrib, ← mul_assoc, ← map_mul,
        ← Finset.sum_mul, ← map_sum, mul_div_assoc]

set_option maxHeartbeats 1000000 in
private lemma line_outside_chart {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (hp : p k ≠ 0) (v : {i : Fin (n + 1) // i ≠ k} → ℂ)
    (j : {i : Fin (n + 1) // i ≠ k}) (hj : v j ≠ 0)
    (x : ProjectiveSpace (Fin (n + 1)))
    (hx : x ∈ (linearLocus {p, liftDirection k v} : Set (ProjectiveSpace (Fin (n + 1)))))
    (hxj : centeredCoord p k j ∈ x.asHomogeneousIdeal) :
    x ∈ (linearLocus {p} : Set (ProjectiveSpace (Fin (n + 1)))) := by
  intro g hg
  change g ∈ x.asHomogeneousIdeal.toIdeal
  have hi (i : {i : Fin (n + 1) // i ≠ k}) :
      centeredCoord p k i ∈ x.asHomogeneousIdeal.toIdeal := by
    let y := centeredCoord p k i - C (v i / v j) * centeredCoord p k j
    have hy : y ∈ x.asHomogeneousIdeal.toIdeal := hx (show
      y.IsHomogeneous 1 ∧ ∀ w ∈ ({p, liftDirection k v} : Set (Fin (n + 1) → ℂ)),
        eval w y = 0 from by
      refine ⟨(centeredCoord_hom p k i).sub ((centeredCoord_hom p k j).C_mul _), ?_⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with he | hw
      · rw [he]
        simp [y, centeredCoord_eval_p p k hp]
      · rw [Set.mem_singleton_iff.mp hw]
        simp [y, centeredCoord_eval_v, div_mul_cancel₀ _ hj])
    let I : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := x.asHomogeneousIdeal.toIdeal
    have ha : C (v i / v j) * centeredCoord p k j ∈ I :=
      Ideal.mul_mem_left I _ (show centeredCoord p k j ∈ I from hxj)
    have hb : y + C (v i / v j) * centeredCoord p k j ∈ I := I.add_mem hy ha
    change centeredCoord p k i ∈ I
    rw [show centeredCoord p k i = y + C (v i / v j) * centeredCoord p k j from
      (sub_add_cancel _ _).symm]
    exact hb
  rw [linear_combination_centered p k hp g hg.1 (hg.2 p (Set.mem_singleton _))]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hi i)

section PolynomialCharts

open HomogeneousLocalization

variable {ι : Type u} {K : Type u} [Field K] [DecidableEq ι]

noncomputable local instance chartGrading : GradedAlgebra (homogeneousSubmodule ι K) :=
  MvPolynomial.gradedAlgebra


private noncomputable def zeroCoeff : K →+* (homogeneousSubmodule ι K 0) :=
  (GradedRing.projZeroRingHom' (homogeneousSubmodule ι K)).comp C

private lemma zeroCoeff_coe (c : K) : ((zeroCoeff c : (homogeneousSubmodule ι K 0)) : (MvPolynomial ι K)) = C c := by
  exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (homogeneousSubmodule ι K)
    ⟨C c, isHomogeneous_C ι c⟩)

private lemma zeroCoeff_surj : Function.Surjective (zeroCoeff : K →+* (homogeneousSubmodule ι K 0)) := by
  intro a
  have ha : a.1 ∈ (1 : Submodule K (MvPolynomial ι K)) := homogeneousSubmodule_zero (σ := ι) (R := K) ▸ a.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp ha
  exact ⟨c, Subtype.ext ((zeroCoeff_coe c).trans hc)⟩

private lemma coord_mem (i : ι) : (X i : (MvPolynomial ι K)) ∈ (homogeneousSubmodule ι K) 1 :=
  isHomogeneous_X K i

private noncomputable def ratio (k i : ι) : (Away (homogeneousSubmodule ι K) (X k)) :=
  Away.mk (homogeneousSubmodule ι K) (coord_mem (K := K) k) 1 (X i) (coord_mem (K := K) i)

private lemma ratio_self (k : ι) : ratio (K := K) k k = 1 := by
  apply HomogeneousLocalization.val_injective
  unfold ratio
  rw [Away.val_mk, val_one, Localization.mk_eq_mk']
  simpa only [pow_one] using IsLocalization.mk'_self (Localization.Away (X k : (MvPolynomial ι K)))
    (show (X k : (MvPolynomial ι K)) ∈ Submonoid.powers (X k) from ⟨1, pow_one _⟩)

private noncomputable def chartCoeff (x : (MvPolynomial ι K)) : K →+* Away (homogeneousSubmodule ι K) x :=
  (fromZeroRingHom (homogeneousSubmodule ι K) _).comp zeroCoeff

noncomputable local instance chartAlgebra (x : (MvPolynomial ι K)) : Algebra K (Away (homogeneousSubmodule ι K) x) :=
  (chartCoeff x).toAlgebra

private noncomputable def chartHom (k : ι) : (MvPolynomial {i : ι // i ≠ k} K) →ₐ[K] (Away (homogeneousSubmodule ι K) (X k)) :=
  aeval fun i ↦ ratio k i

private noncomputable def normalizeVar (k : ι) (i : ι) : (MvPolynomial {i : ι // i ≠ k} K) :=
  if h : i = k then 1 else X ⟨i, h⟩

private lemma normalizeVar_k (k : ι) : normalizeVar (K := K) k k = 1 := by
  simp [normalizeVar]

private noncomputable def forgetK (k : ι) : (MvPolynomial ι K) →ₐ[K] (MvPolynomial {i : ι // i ≠ k} K) :=
  aeval (normalizeVar k)

private lemma forgetK_X_k (k : ι) : forgetK (K := K) k (X k) = 1 := by
  rw [forgetK, aeval_X, normalizeVar_k]

private noncomputable def chartInv (k : ι) : (Away (homogeneousSubmodule ι K) (X k)) →+* (MvPolynomial {i : ι // i ≠ k} K) :=
  (Localization.awayLift (forgetK k).toRingHom (X k)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [forgetK_X_k]⟩)).comp
    (algebraMap (Away (homogeneousSubmodule ι K) (X k)) (Localization.Away (X k)))

private lemma chartInv_mk (k : ι) (n : ℕ) (a : (MvPolynomial ι K)) (ha : a ∈ (homogeneousSubmodule ι K) (n • 1)) :
    chartInv k (Away.mk (homogeneousSubmodule ι K) (coord_mem (K := K) k) n a ha) = forgetK k a := by
  change Localization.awayLift (forgetK k).toRingHom (X k)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [forgetK_X_k]⟩)
    (Localization.mk a ⟨X k ^ n, n, rfl⟩) = _
  rw [Localization.awayLift_mk (forgetK k).toRingHom (X k) a (1 : (MvPolynomial {i : ι // i ≠ k} K))
    (by simp [forgetK_X_k]) n, one_pow, mul_one]
  rfl

set_option maxHeartbeats 1500000 in
private lemma chartInv_comp_chartHom (k : ι) :
    (chartInv k).comp (chartHom (K := K) k).toRingHom = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change chartInv k (chartHom k (C c)) = C c
    rw [show chartHom k (C c) = chartCoeff (X k) c from (chartHom k).commutes c]
    have hC : chartCoeff (X k) c = Away.mk (homogeneousSubmodule ι K) (coord_mem (K := K) k) 0 (C c)
        (show C c ∈ (homogeneousSubmodule ι K) (0 • 1) from by simpa using isHomogeneous_C ι c) := by
      apply HomogeneousLocalization.val_injective
      change Localization.mk ((zeroCoeff c : (homogeneousSubmodule ι K 0)) : (MvPolynomial ι K)) 1 = _
      rw [zeroCoeff_coe]
      rfl
    rw [hC]
    exact (chartInv_mk k 0 _ _).trans (aeval_C _ _)
  · intro i
    change chartInv k (chartHom k (X i)) = X i
    rw [chartHom, aeval_X, ratio, chartInv_mk, forgetK, aeval_X]
    simp [normalizeVar, i.property]
 
private lemma chartHom_injective (k : ι) : Function.Injective (chartHom (K := K) k) := by
  apply Function.LeftInverse.injective (g := chartInv k)
  intro a
  exact RingHom.congr_fun (chartInv_comp_chartHom k) a

private lemma chartHom_surjective [Fintype ι] (k : ι) :
    Function.Surjective (chartHom (K := K) k) := by
  classical
  let V := (chartHom (K := K) k).range
  have hgen : Algebra.adjoin (homogeneousSubmodule ι K 0) (Set.range (X : ι → (MvPolynomial ι K))) = ⊤ := by
    apply top_unique
    intro a ha
    clear ha
    induction a using MvPolynomial.induction_on with
    | C c =>
      have hc := (Algebra.adjoin (homogeneousSubmodule ι K 0) (Set.range (X : ι → (MvPolynomial ι K)))).algebraMap_mem (zeroCoeff c)
      rwa [show algebraMap (homogeneousSubmodule ι K 0) (MvPolynomial ι K) (zeroCoeff c) = C c from zeroCoeff_coe c] at hc
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hcoeff (c : (homogeneousSubmodule ι K 0)) : fromZeroRingHom (homogeneousSubmodule ι K) _ c ∈ V := by
    obtain ⟨b, rfl⟩ := zeroCoeff_surj c
    exact ⟨C b, (chartHom k).commutes b⟩
  have hratio (i : ι) : ratio (K := K) k i ∈ V := by
    by_cases hi : i = k
    · subst i
      rw [ratio_self]
      exact V.one_mem
    · exact ⟨X ⟨i, hi⟩, aeval_X _ _⟩
  intro z
  change z ∈ V
  have hspan := Away.span_mk_prod_pow_eq_top (coord_mem (K := K) k) X hgen
    (fun _ ↦ 1) (coord_mem (K := K))
  have hz := hspan.symm ▸ (show z ∈ (⊤ : Submodule (homogeneousSubmodule ι K 0) ((Away (homogeneousSubmodule ι K) (X k)))) from Submodule.mem_top)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ai, hai, rfl⟩ := hz
    have heq : (∏ i, ratio (K := K) k i ^ ai i) =
        Away.mk (homogeneousSubmodule ι K) (coord_mem (K := K) k) a (∏ i, X i ^ ai i)
          (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun i _ ↦ coord_mem (K := K) i) := by
      apply (show Function.Injective (algebraMap ((Away (homogeneousSubmodule ι K) (X k))) (Localization.Away (X k : (MvPolynomial ι K))))
        from HomogeneousLocalization.val_injective _)
      simp only [map_prod, map_pow]
      simp only [HomogeneousLocalization.algebraMap_apply, ratio, Away.val_mk,
        Localization.mk_pow, Localization.mk_prod, SubmonoidClass.coe_finsetProd,
        SubmonoidClass.coe_pow, ← pow_mul, mul_one,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, pow_one]
      exact congrArg (fun n : ℕ ↦ (X k : (MvPolynomial ι K)) ^ n) (by simpa using hai)
    rw [← heq]
    exact V.prod_mem fun i _ ↦ V.pow_mem (hratio i) _
  | zero => exact V.zero_mem
  | add x y _ _ hx hy => exact V.add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def]
    exact V.mul_mem (hcoeff c) hx

private noncomputable def chartEquiv [Fintype ι] (k : ι) : (MvPolynomial {i : ι // i ≠ k} K) ≃ₐ[K] (Away (homogeneousSubmodule ι K) (X k)) :=
  AlgEquiv.ofBijective (chartHom k) ⟨chartHom_injective k, chartHom_surjective k⟩

private lemma chartEquiv_symm_mk [Fintype ι] (j : ι) (m : ℕ) (a : MvPolynomial ι K)
    (ha : a ∈ homogeneousSubmodule ι K (m • 1)) :
    (chartEquiv j).symm (Away.mk _ (coord_mem j) m a ha) = forgetK j a := by
  rw [← chartInv_mk j m a ha]
  generalize Away.mk _ (coord_mem j) m a ha = z
  obtain ⟨b, rfl⟩ := (chartEquiv j).surjective z
  rw [AlgEquiv.symm_apply_apply]
  exact (RingHom.congr_fun (chartInv_comp_chartHom j) b).symm

private lemma irrelevant_le_coordSpan :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι K)).toIdeal ≤ Ideal.span (Set.range (X : ι → (MvPolynomial ι K))) := by
  rw [HomogeneousIdeal.irrelevant_eq_span]
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hz
  obtain ⟨m, hm, hz⟩ := hz
  change z.IsHomogeneous m at hz
  change z ∈ MvPolynomial.idealOfVars ι K
  rw [← pow_one (MvPolynomial.idealOfVars ι K), MvPolynomial.mem_pow_idealOfVars_iff]
  intro mon hmon
  have hdeg : mon.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hz (mem_support_iff.mp hmon)
  exact hdeg.symm ▸ hm

private noncomputable def projectiveCoordCover :
    (Proj (homogeneousSubmodule ι K)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (homogeneousSubmodule ι K) X (coord_mem (K := K))
    (fun _ ↦ Nat.one_pos) irrelevant_le_coordSpan

private lemma chartCoeff_mk (x : (MvPolynomial ι K)) {d : ℕ} (hx : x ∈ (homogeneousSubmodule ι K) d) (c : K) :
    chartCoeff x c = Away.mk (homogeneousSubmodule ι K) hx 0 (C c)
      (show C c ∈ (homogeneousSubmodule ι K) (0 • d) from by simpa using isHomogeneous_C ι c) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((zeroCoeff c : (homogeneousSubmodule ι K 0)) : (MvPolynomial ι K)) 1 = _
  rw [zeroCoeff_coe]
  rfl

private lemma chartHom_X (k : ι) (i : {i : ι // i ≠ k}) :
    chartHom (K := K) k (X i) = ratio k i.val := aeval_X _ _

private lemma awayι_toField (x : (MvPolynomial ι K)) {d : ℕ} (hx : x ∈ (homogeneousSubmodule ι K) d) (hd : 0 < d) :
    Proj.awayι (homogeneousSubmodule ι K) x hx hd ≫
      (Proj.toSpecZero (homogeneousSubmodule ι K) ≫ Spec.map (CommRingCat.ofHom (zeroCoeff : K →+* (homogeneousSubmodule ι K 0)))) =
      Spec.map (CommRingCat.ofHom (chartCoeff x)) := by
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private noncomputable def polynomialChartι [Fintype ι] (k : ι) :
    Spec (CommRingCat.of ((MvPolynomial {i : ι // i ≠ k} K))) ⟶ Proj (homogeneousSubmodule ι K) :=
  Spec.map (CommRingCat.ofHom (chartEquiv (K := K) k).symm.toRingHom) ≫
    Proj.awayι (homogeneousSubmodule ι K) (X k) (coord_mem (K := K) k) Nat.one_pos

private lemma polynomialChartι_isOpenImmersion [Fintype ι] (k : ι) :
    IsOpenImmersion (polynomialChartι (K := K) k) := by
  let e : CommRingCat.of ((Away (homogeneousSubmodule ι K) (X k))) ≅ CommRingCat.of ((MvPolynomial {i : ι // i ≠ k} K)) :=
    (chartEquiv (K := K) k).symm.toRingEquiv.toCommRingCatIso
  change IsOpenImmersion (Spec.map e.hom ≫ _)
  infer_instance

private lemma polynomialChartι_opensRange [Fintype ι] (k : ι) :
    letI := polynomialChartι_isOpenImmersion (K := K) k
    (polynomialChartι (K := K) k).opensRange = Proj.basicOpen (homogeneousSubmodule ι K) (X k) := by
  letI := polynomialChartι_isOpenImmersion (K := K) k
  let e : CommRingCat.of ((Away (homogeneousSubmodule ι K) (X k))) ≅ CommRingCat.of ((MvPolynomial {i : ι // i ≠ k} K)) :=
    (chartEquiv (K := K) k).symm.toRingEquiv.toCommRingCatIso
  change (Spec.map e.hom ≫ Proj.awayι (homogeneousSubmodule ι K) (X k) (coord_mem (K := K) k) Nat.one_pos).opensRange = _
  apply SetLike.coe_injective
  change Set.range ((Proj.awayι (homogeneousSubmodule ι K) (X k) (coord_mem (K := K) k) Nat.one_pos) ∘
    (Spec.map e.hom : _ ⟶ _)) = _
  have hs : Function.Surjective (Spec.map e.hom) := (Spec.map e.hom).homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ]
  exact congrArg SetLike.coe (Proj.opensRange_awayι (homogeneousSubmodule ι K) (X k) (coord_mem (K := K) k) Nat.one_pos)

private lemma polynomialChartι_toField [Fintype ι] (k : ι) :
    polynomialChartι (K := K) k ≫
      (Proj.toSpecZero (homogeneousSubmodule ι K) ≫ Spec.map (CommRingCat.ofHom (zeroCoeff : K →+* (homogeneousSubmodule ι K 0)))) =
      Spec.map (CommRingCat.ofHom (algebraMap K ((MvPolynomial {i : ι // i ≠ k} K)))) := by
  rw [polynomialChartι, Category.assoc, awayι_toField, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (chartEquiv (K := K) k).symm.commutes c

end PolynomialCharts

private lemma smooth_pullback_on_etale_open {X Y L S : Scheme.{u}} {f : X ⟶ Y}
    {g : L ⟶ Y} {s : Y ⟶ S} {d : ℕ}
    (U : X.Opens) [Etale (U.ι ≫ f)] [SmoothOfRelativeDimension d (g ≫ s)] :
    SmoothOfRelativeDimension d
      ((pullback.fst f g ⁻¹ᵁ U).ι ≫ pullback.fst f g ≫ f ≫ s) := by
  let V := pullback.fst f g ⁻¹ᵁ U
  let β : V.toScheme ⟶ L := V.ι ≫ pullback.snd f g
  have H : IsPullback β ((pullback.fst f g) ∣_ U) g (U.ι ≫ f) :=
    (isPullback_morphismRestrict (pullback.fst f g) U).flip.paste_horiz
      (IsPullback.of_hasPullback f g).flip
  haveI : Etale β := MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance
  haveI : SmoothOfRelativeDimension 0 β := inferInstance
  have hs : SmoothOfRelativeDimension (0 + d) (β ≫ g ≫ s) := inferInstance
  simpa only [zero_add, β, Category.assoc, ← pullback.condition_assoc] using hs

private lemma smooth_pullback_glue {X Y L S : Scheme.{u}} {f : X ⟶ Y} {g : L ⟶ Y}
    {s : Y ⟶ S} {d : ℕ} (W : Y.Opens)
    [SmoothOfRelativeDimension d (g ≫ s)]
    (hopen : SmoothOfRelativeDimension d
      (((pullback.fst f g ≫ f) ⁻¹ᵁ W).ι ≫ pullback.fst f g ≫ f ≫ s))
    (hetale : ∀ x : X, f x ∈ Set.range g → f x ∉ W →
      ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)) :
    SmoothOfRelativeDimension d (pullback.fst f g ≫ f ≫ s) := by
  classical
  have hlocal (z : ↥(pullback f g)) : ∃ V : (pullback f g).Opens, z ∈ V ∧
      SmoothOfRelativeDimension d (V.ι ≫ pullback.fst f g ≫ f ≫ s) := by
    by_cases hz : f (pullback.fst f g z) ∈ W
    · exact ⟨(pullback.fst f g ≫ f) ⁻¹ᵁ W, hz, hopen⟩
    have he : f (pullback.fst f g z) = g (pullback.snd f g z) :=
      congrArg (fun m : pullback f g ⟶ Y ↦ m z) pullback.condition
    obtain ⟨U, hU, heU⟩ := hetale (pullback.fst f g z) ⟨_, he.symm⟩ hz
    letI : Etale (U.ι ≫ f) := heU
    exact ⟨pullback.fst f g ⁻¹ᵁ U, hU, smooth_pullback_on_etale_open U⟩
  letI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} d) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  choose V hzV hV using hlocal
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension.{u} d)
    (f := pullback.fst f g ≫ f ≫ s) V ?_ hV
  exact top_le_iff.mp fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hzV z⟩

section GradedPolynomial

variable {K : Type u} [Field K] {α β : Type u}

noncomputable local instance (τ : Type u) : GradedAlgebra (homogeneousSubmodule τ K) :=
  MvPolynomial.gradedAlgebra

private noncomputable def gradedSubst (z : α → MvPolynomial β K)
    (hz : ∀ i, (z i).IsHomogeneous 1) :
    homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K where
  __ := (aeval z).toRingHom
  map_mem := fun h ↦ by
    rename_i d a
    change ((aeval z) a).IsHomogeneous d
    simpa only [one_mul] using
      (show a.IsHomogeneous d from h).aeval z hz

private lemma gradedSubst_X (z : α → MvPolynomial β K) (hz) (i : α) :
    gradedSubst z hz (X i) = z i := aeval_X _ _

private lemma gradedSubst_C (z : α → MvPolynomial β K) (hz) (c : K) :
    gradedSubst z hz (C c) = C c := aeval_C _ _

private lemma gradedSubst_comp_eq_id
    (s : α → MvPolynomial β K) (hs) (t : β → MvPolynomial α K) (ht)
    (h : ∀ i, gradedSubst t ht (s i) = X i) :
    (gradedSubst t ht).comp (gradedSubst s hs) = .id _ := by
  apply GradedRingHom.ext
  intro x
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro c
    change gradedSubst t ht (gradedSubst s hs (C c)) = C c
    rw [gradedSubst_C, gradedSubst_C]
  · intro i
    change gradedSubst t ht (gradedSubst s hs (X i)) = X i
    rw [gradedSubst_X, h]

private lemma irrelevant_le_map_of_gradedSection
    {q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K}
    {s : homogeneousSubmodule β K →+*ᵍ homogeneousSubmodule α K}
    (h : q.comp s = .id _) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule β K) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule α K)).map q := by
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule β K)).toIdeal ≤
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule α K)).toIdeal.map q
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro b hb
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hb
  obtain ⟨m, hm, hb⟩ := hb
  have H : q (s b) = b := DFunLike.congr_fun h b
  rw [← H]
  exact Ideal.mem_map_of_mem q
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hm (s.map_mem hb))

open HomogeneousLocalization in
private lemma awayMap_surjective_of_gradedSection
    {q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K}
    {s : homogeneousSubmodule β K →+*ᵍ homogeneousSubmodule α K}
    (h : q.comp s = .id _) {x : MvPolynomial α K} {d : ℕ}
    (hx : x ∈ homogeneousSubmodule α K d) : Function.Surjective (Away.map q x) := by
  intro z
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective _ (q.map_mem hx) z
  refine ⟨Away.mk _ hx m (s b) (s.map_mem hb), ?_⟩
  simp only [Away.map_mk]
  have H : q (s b) = b := DFunLike.congr_fun h b
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, H]
  rfl

open HomogeneousLocalization in
private lemma projMap_closed_of_gradedSection
    {q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K}
    {s : homogeneousSubmodule β K →+*ᵍ homogeneousSubmodule α K}
    (h : q.comp s = .id _) :
    IsClosedImmersion (Proj.map q (irrelevant_le_map_of_gradedSection h)) := by
  let f := Proj.map q (irrelevant_le_map_of_gradedSection h)
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) (f := f)
    (Proj.affineOpenCover (homogeneousSubmodule α K)).openCover
  intro i
  rcases i with ⟨⟨d, hd⟩, ⟨x, hx⟩⟩
  let ix := Proj.awayι _ x hx hd
  let iy := Proj.awayι _ (q x) (q.map_mem hx) hd
  let φ := Spec.map (CommRingCat.ofHom (Away.map q x))
  have H : iy ≫ f = φ ≫ ix :=
    Proj.awayι_comp_map q (irrelevant_le_map_of_gradedSection h) hd x hx
  have hpb : IsPullback φ iy ix f := by
    letI : IsOpenImmersion ix :=
      IsOpenImmersion.comp (Proj.basicOpenIsoSpec _ x hx hd).inv (Proj.basicOpen _ x).ι
    letI : IsOpenImmersion iy :=
      IsOpenImmersion.comp (Proj.basicOpenIsoSpec _ (q x) (q.map_mem hx) hd).inv (Proj.basicOpen _ (q x)).ι
    refine IsOpenImmersion.isPullback φ iy ix f H ?_
    rw [show ix.opensRange = Proj.basicOpen _ x from Proj.opensRange_awayι ..,
      show iy.opensRange = Proj.basicOpen _ (q x) from Proj.opensRange_awayι ..]
    exact Proj.map_preimage_basicOpen q _ x
  change IsClosedImmersion (pullback.snd f ix)
  have hφ : IsClosedImmersion φ := IsClosedImmersion.spec_of_surjective _
    (awayMap_surjective_of_gradedSection h hx)
  rw [← hpb.flip.isoPullback_inv_snd]
  letI : IsClosedImmersion φ := hφ
  infer_instance

end GradedPolynomial
section Pencil

variable {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
  (v : {i : Fin (n + 1) // i ≠ k} → ℂ)
  (j : {i : Fin (n + 1) // i ≠ k})

private noncomputable def pencilQ :
    homogeneousSubmodule (Fin (n + 1)) ℂ →+*ᵍ homogeneousSubmodule Bool ℂ :=
  gradedSubst (fun i ↦ C (p i / p k) * X false +
    C (liftDirection k v i / v j) * X true) (fun i ↦
      (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))

private lemma pencilQ_X (i : Fin (n + 1)) :
    pencilQ p k v j (X i) = C (p i / p k) * X false +
      C (liftDirection k v i / v j) * X true := aeval_X _ _

private lemma pencilQ_C (c : ℂ) : pencilQ p k v j (C c) = C c := aeval_C _ _

private lemma pencilQ_Xk (hp : p k ≠ 0) :
    pencilQ p k v j (X k) = X false := by
  rw [pencilQ_X]
  simp [liftDirection, hp]

private lemma pencilQ_centered (hp : p k ≠ 0) (i : {a : Fin (n + 1) // a ≠ k}) :
    pencilQ p k v j (centeredCoord p k i) = C (v i / v j) * X true := by
  simp [centeredCoord, pencilQ_X, pencilQ_C, pencilQ_Xk p k v j hp,
    liftDirection, i.property]

private lemma pencilQ_centered_j (hp : p k ≠ 0) (hj : v j ≠ 0) :
    pencilQ p k v j (centeredCoord p k j) = X true := by
  rw [pencilQ_centered p k v j hp j, div_self hj, map_one, one_mul]

private noncomputable def pencilS :
    homogeneousSubmodule Bool ℂ →+*ᵍ homogeneousSubmodule (Fin (n + 1)) ℂ :=
  gradedSubst (fun b ↦ if b then centeredCoord p k j else X k) (fun b ↦ by
    cases b
    · exact isHomogeneous_X ℂ k
    · exact centeredCoord_hom p k j)

private lemma pencilS_X (b : Bool) :
    pencilS p k j (X b) = if b then centeredCoord p k j else X k := aeval_X _ _

private lemma pencilS_C (c : ℂ) : pencilS p k j (C c) = C c := aeval_C _ _

private lemma pencilQS (hp : p k ≠ 0) (hj : v j ≠ 0) :
    (pencilQ p k v j).comp (pencilS p k j) = .id _ := by
  apply gradedSubst_comp_eq_id
  intro b
  cases b
  · exact pencilQ_Xk p k v j hp
  · exact pencilQ_centered_j p k v j hp hj

private lemma pencilQ_linear
    (a : MvPolynomial (Fin (n + 1)) ℂ) (ha : a.IsHomogeneous 1) :
    pencilQ p k v j a =
      C (eval p a / p k) * X false +
      C (eval (liftDirection k v) a / v j) * X true := by
  have hm : a ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1 := ha
  clear ha
  rw [homogeneousSubmodule_one_eq_span_X] at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [pencilQ_X, eval_X]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, ha, hb, add_div, add_mul]
    abel
  | smul c a _ ha =>
    simp only [smul_eq_C_mul, map_mul, eval_C, pencilQ_C, ha, mul_add, mul_div_assoc]
    simp only [map_mul, mul_assoc]

private noncomputable def pencilEmbedding (hp : p k ≠ 0) (hj : v j ≠ 0) :
    ProjectiveSpace Bool ⟶ ProjectiveSpace (Fin (n + 1)) :=
  Proj.map (pencilQ p k v j) (irrelevant_le_map_of_gradedSection (pencilQS p k v j hp hj))

private lemma pencilEmbedding_range (hp : p k ≠ 0) (hj : v j ≠ 0) :
    Set.range (pencilEmbedding p k v j hp hj) =
      (linearLocus {p, liftDirection k v} : Set (ProjectiveSpace (Fin (n + 1)))) := by
  classical
  let q := pencilQ p k v j
  let s := pencilS p k j
  have hqs : q.comp s = .id _ := pencilQS p k v j hp hj
  have hsurj : Function.Surjective q := fun b ↦ ⟨s b, DFunLike.congr_fun hqs b⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩ a ha
    change q a ∈ y.asHomogeneousIdeal
    rw [pencilQ_linear p k v j a ha.1,
      ha.2 p (by simp), ha.2 (liftDirection k v) (by simp)]
    simp
  · intro hx
    let I := x.asHomogeneousIdeal.toIdeal
    have hker : RingHom.ker q.toRingHom ≤ I := by
      let π := Ideal.Quotient.mk I
      have H : π.comp (s.comp q).toRingHom = π := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change π (s (q (C c))) = π (C c)
          rw [pencilQ_C, pencilS_C]
        · intro i
          change π (s (q (X i))) = π (X i)
          symm
          apply Ideal.Quotient.eq.mpr
          apply hx
          refine ⟨(isHomogeneous_X ℂ i).sub ((s.comp q).map_mem (isHomogeneous_X ℂ i)), ?_⟩
          intro w hw
          change eval w (X i - s (q (X i))) = 0
          rw [pencilQ_X, map_add, map_mul, map_mul, pencilS_C, pencilS_C,
            pencilS_X, pencilS_X]
          rcases Set.mem_insert_iff.mp hw with e | hw
          · subst w
            simp [centeredCoord_eval_p p k hp, div_mul_cancel₀ _ hp]
          · rw [Set.mem_singleton_iff.mp hw]
            by_cases hi : i = k
            · subst i
              simp [liftDirection]
            · let a : {i : Fin (n + 1) // i ≠ k} := ⟨i, hi⟩
              have ha : liftDirection k v i = v a := by simp [a, liftDirection, hi]
              simp [ha, centeredCoord_eval_v, liftDirection, div_mul_cancel₀ _ hj]
      intro a ha
      change q a = 0 at ha
      have H' := RingHom.congr_fun H a
      change π (s (q a)) = π a at H'
      rw [ha, map_zero, map_zero] at H'
      exact Ideal.Quotient.eq_zero_iff_mem.mp H'.symm
    let J := x.asHomogeneousIdeal.map q
    have hJ : J.toIdeal.comap q = I := by
      change (I.map q).comap q = I
      rw [Ideal.comap_map_of_surjective q hsurj, sup_eq_left]
      exact hker
    letI : I.IsPrime := x.isPrime
    have hprime : J.toIdeal.IsPrime := by
      exact Ideal.map_isPrime_of_surjective hsurj hker
    have hirr : ¬ HomogeneousIdeal.irrelevant _ ≤ J := by
      intro H
      apply x.not_irrelevant_le
      change (HomogeneousIdeal.irrelevant _).toIdeal ≤ I
      rw [← hJ, HomogeneousIdeal.irrelevant_eq_span]
      apply Ideal.span_le.mpr
      intro a ha
      simp only [Set.mem_iUnion, SetLike.mem_coe] at ha
      obtain ⟨m, hm, ha⟩ := ha
      exact H (HomogeneousIdeal.mem_irrelevant_of_mem _ hm (q.map_mem ha))
    refine ⟨⟨J, hprime, hirr⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    exact HomogeneousIdeal.ext hJ

end Pencil


section NormalizedChart

open HomogeneousLocalization

variable {K : Type u} [Field K] {α β γ : Type u}

noncomputable local instance (τ : Type u) : GradedAlgebra (homogeneousSubmodule τ K) :=
  MvPolynomial.gradedAlgebra

private noncomputable def normalizedMap
    (q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K)
    {x : MvPolynomial α K} {y : MvPolynomial β K} (H : q x = y) :
    Away (homogeneousSubmodule α K) x →+* Away (homogeneousSubmodule β K) y :=
  H ▸ Away.map q x

private lemma normalizedMap_mk
    (q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K)
    {x : MvPolynomial α K} {y : MvPolynomial β K} (H : q x = y)
    {d : ℕ} (hx : x ∈ homogeneousSubmodule α K d)
    (m : ℕ) (a : MvPolynomial α K) (ha : a ∈ homogeneousSubmodule α K (m • d)) :
    normalizedMap q H (Away.mk _ hx m a ha) =
      Away.mk _ (H ▸ q.map_mem hx) m (q a) (q.map_mem ha) := by
  subst y
  exact Away.map_mk ..

private lemma normalizedMap_comp
    (q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule β K)
    (r : homogeneousSubmodule β K →+*ᵍ homogeneousSubmodule γ K)
    {x : MvPolynomial α K} {y : MvPolynomial β K} {z : MvPolynomial γ K}
    (H : q x = y) (H' : r y = z) :
    (normalizedMap r H').comp (normalizedMap q H) =
      normalizedMap (r.comp q) (show r (q x) = z from H ▸ H') := by
  subst y
  subst z
  exact (Away.map_comp q r x).symm

private lemma normalizedMap_id (x : MvPolynomial α K) :
    normalizedMap (.id (homogeneousSubmodule α K)) (x := x) rfl = .id _ :=
  HomogeneousLocalization.map_id _ _

private lemma normalizedMap_eq_id
    (q : homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule α K)
    (hq : q = .id _) (x : MvPolynomial α K) (H : q x = x) :
    normalizedMap q H = .id _ := by
  subst q
  exact normalizedMap_id _

private noncomputable def shearVar (k : α) (w : α → K) (i : α) : MvPolynomial α K :=
  X i + C (w i) * X k

private noncomputable def shear (k : α) (w : α → K) :
    homogeneousSubmodule α K →+*ᵍ homogeneousSubmodule α K :=
  gradedSubst (shearVar k w) (fun i ↦
    (isHomogeneous_X K i).add (isHomogeneous_C_mul_X _ _))

private lemma shear_X (k : α) (w : α → K) (i : α) : shear k w (X i) = shearVar k w i :=
  gradedSubst_X _ _ _

private lemma shear_C (k : α) (w : α → K) (c : K) : shear k w (C c) = C c :=
  gradedSubst_C _ _ _

private lemma shear_cancel (k : α) (w : α → K) (hw : w k = 0) :
    (shear k (-w)).comp (shear k w) = .id _ := by
  apply gradedSubst_comp_eq_id
  intro i
  change shear k (-w) (shearVar k w i) = X i
  rw [shearVar, map_add, map_mul, shear_X, shear_C, shear_X]
  simp [shearVar, hw]

private noncomputable def shearAwayIso (k : α) (w : α → K) (hw : w k = 0) (j : α) :
    Away (homogeneousSubmodule α K) (X j) ≃+*
      Away (homogeneousSubmodule α K) (shearVar k w j) := by
  let q := shear k w
  let r := shear k (-w)
  have hrq : r.comp q = .id _ := shear_cancel k w hw
  have hqr : q.comp r = .id _ := by
    simpa only [neg_neg] using shear_cancel k (-w) (by simpa using hw)
  have H : q (X j) = shearVar k w j := shear_X k w j
  have H' : r (shearVar k w j) = X j := by
    rw [← H]
    exact DFunLike.congr_fun hrq (X j)
  refine RingEquiv.ofRingHom (normalizedMap q H) (normalizedMap r H') ?_ ?_
  · rw [normalizedMap_comp]
    exact normalizedMap_eq_id _ hqr _ _
  · rw [normalizedMap_comp]
    exact normalizedMap_eq_id _ hrq _ _

end NormalizedChart

section CenteredProjection

open HomogeneousLocalization

variable {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
  (j : {i : Fin (n + 1) // i ≠ k})

private noncomputable def centerWeight (i : Fin (n + 1)) : ℂ :=
  if i = k then 0 else -(p i / p k)

private lemma centerWeight_zero : centerWeight p k k = 0 := by simp [centerWeight]

private lemma shearVar_centered (i : {i : Fin (n + 1) // i ≠ k}) :
    shearVar k (centerWeight p k) i.val = centeredCoord p k i := by
  simp [centerWeight, shearVar, centeredCoord, i.property, sub_eq_add_neg]

private abbrev FullCoords (j : Fin (n + 1)) := {i : Fin (n + 1) // i ≠ j}
private abbrev DirectionCoords (j : {i : Fin (n + 1) // i ≠ k}) :=
  {i : {a : Fin (n + 1) // a ≠ k} // i ≠ j}

private def dirInFull (a : DirectionCoords k j) : FullCoords j.val :=
  ⟨a.val.val, fun h ↦ a.property (Subtype.ext h)⟩

private def fullToDir (a : {i : FullCoords j.val // i.val ≠ k}) : DirectionCoords k j :=
  ⟨⟨a.val.val, a.property⟩, fun h ↦ a.val.property (congrArg Subtype.val h)⟩

private noncomputable def centerChartEquiv :
    MvPolynomial (FullCoords j.val) ℂ ≃+*
      Away (homogeneousSubmodule (Fin (n + 1)) ℂ) (shearVar k (centerWeight p k) j.val) :=
  letI := chartAlgebra (X j.val : MvPolynomial (Fin (n + 1)) ℂ)
  (chartEquiv (K := ℂ) j.val).toRingEquiv.trans
    (shearAwayIso k (centerWeight p k) (centerWeight_zero p k) j.val)

private lemma centerChartEquiv_apply (z : MvPolynomial (FullCoords j.val) ℂ) :
    centerChartEquiv p k j z =
      normalizedMap (shear k (centerWeight p k)) (shear_X k (centerWeight p k) j.val)
        (chartHom j.val z) := rfl

private lemma centerChartEquiv_C (c : ℂ) :
    centerChartEquiv p k j (C c) =
      chartCoeff (shearVar k (centerWeight p k) j.val) c := by
  letI := chartAlgebra (X j.val : MvPolynomial (Fin (n + 1)) ℂ)
  change _ = chartCoeff (shearVar k (centerWeight p k) j.val) c
  rw [centerChartEquiv_apply]
  rw [show chartHom j.val (C c) = chartCoeff (X j.val) c from (chartHom j.val).commutes c]
  rw [chartCoeff_mk (X j.val) (coord_mem j.val), normalizedMap_mk,
    chartCoeff_mk _ (show shearVar k (centerWeight p k) j.val ∈ _ from
      (isHomogeneous_X ℂ j.val).add (isHomogeneous_C_mul_X _ _))]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, shear_C]

private lemma centerChartEquiv_X (a : FullCoords j.val) :
    centerChartEquiv p k j (X a) = Away.mk (homogeneousSubmodule (Fin (n + 1)) ℂ)
      (show shearVar k (centerWeight p k) j.val ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1 from
        (isHomogeneous_X ℂ j.val).add (isHomogeneous_C_mul_X _ _)) 1
      (shearVar k (centerWeight p k) a.val)
      (show shearVar k (centerWeight p k) a.val ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (1 • 1) from
        (isHomogeneous_X ℂ a.val).add (isHomogeneous_C_mul_X _ _)) := by
  rw [centerChartEquiv_apply, chartHom_X, ratio, normalizedMap_mk]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, shear_X]

private lemma shearVar_mem (a : Fin (n + 1)) :
    shearVar k (centerWeight p k) a ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1 :=
  (isHomogeneous_X ℂ a).add (isHomogeneous_C_mul_X (centerWeight p k a) k)

private noncomputable def centerChartι :
    Spec (CommRingCat.of (MvPolynomial (FullCoords j.val) ℂ)) ⟶ ProjectiveSpace (Fin (n + 1)) :=
  Spec.map (CommRingCat.ofHom (centerChartEquiv p k j).symm.toRingHom) ≫
    Proj.awayι _ _ (shearVar_mem p k j.val) Nat.one_pos

private lemma centerChartι_isOpenImmersion : IsOpenImmersion (centerChartι p k j) := by
  let e := (centerChartEquiv p k j).symm.toCommRingCatIso
  let h := shearVar_mem p k j.val
  change IsOpenImmersion (Spec.map e.hom ≫ Proj.awayι _ _ h Nat.one_pos)
  letI : IsOpenImmersion (Proj.awayι _ _ h Nat.one_pos) := by
    unfold Proj.awayι
    infer_instance
  exact IsOpenImmersion.comp _ _

private lemma shear_basicOpen :
    Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (shearVar k (centerWeight p k) j.val) =
      Proj.basicOpen _ (centeredCoord p k j) := congrArg (Proj.basicOpen _) (shearVar_centered p k j)

private lemma centerChartι_opensRange :
    letI := centerChartι_isOpenImmersion p k j
    (centerChartι p k j).opensRange = Proj.basicOpen _ (centeredCoord p k j) := by
  letI := centerChartι_isOpenImmersion p k j
  let e := (centerChartEquiv p k j).symm.toCommRingCatIso
  change (Spec.map e.hom ≫ Proj.awayι _ _ (shearVar_mem p k j.val) Nat.one_pos).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι, shear_basicOpen]

private lemma centerChartι_toComplex :
    centerChartι p k j ≫ projectiveToComplex (Fin (n + 1)) =
      Spec.map (CommRingCat.ofHom (C : ℂ →+* MvPolynomial (FullCoords j.val) ℂ)) := by
  rw [centerChartι, Category.assoc]
  rw [show Proj.awayι (homogeneousSubmodule (Fin (n + 1)) ℂ)
      (shearVar k (centerWeight p k) j.val) _ Nat.one_pos ≫ projectiveToComplex (Fin (n + 1)) =
    Spec.map (CommRingCat.ofHom (chartCoeff (shearVar k (centerWeight p k) j.val))) from awayι_toField ..]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (centerChartEquiv p k j).symm (chartCoeff _ c) = C c
  rw [← centerChartEquiv_C p k j, RingEquiv.symm_apply_apply]

end CenteredProjection

section ProjectiveProperties

open HomogeneousLocalization

variable (ι : Type) [Fintype ι] [DecidableEq ι]

private lemma affineSpace_smooth (K σ : Type) [Field K] [Fintype σ] :
    SmoothOfRelativeDimension (Fintype.card σ)
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K)))) := by
  classical
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Fintype.card σ))).mpr
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Fintype.card σ))
    (algebraMap K (MvPolynomial σ K))
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact polynomial_relativeDimension K σ

private lemma card_subtype_ne (i : ι) :
    Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl]
  rw [Fintype.card_subtype_eq]

private lemma projective_smooth :
    SmoothOfRelativeDimension (Fintype.card ι - 1) (projectiveToComplex ι) := by
  let d := Fintype.card ι - 1
  letI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension d)
    (f := projectiveToComplex ι)
    (fun i : ι ↦ Proj.basicOpen (homogeneousSubmodule ι ℂ) (X i))
  · exact Proj.iSup_basicOpen_eq_top _ X irrelevant_le_coordSpan
  · intro i
    let g := polynomialChartι (K := ℂ) i
    letI : IsOpenImmersion g := polynomialChartι_isOpenImmersion i
    have hg : g.opensRange = Proj.basicOpen (homogeneousSubmodule ι ℂ) (X i) :=
      polynomialChartι_opensRange i
    have hs : SmoothOfRelativeDimension d (g ≫ projectiveToComplex ι) := by
      rw [show g ≫ projectiveToComplex ι =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial {j : ι // j ≠ i} ℂ))) from
          polynomialChartι_toField i]
      simpa only [d, card_subtype_ne] using affineSpace_smooth ℂ {j : ι // j ≠ i}
    let e := IsOpenImmersion.isoOfRangeEq (Proj.basicOpen (homogeneousSubmodule ι ℂ) (X i)).ι g
      (by simp [← hg])
    have hf : e.hom ≫ g = (Proj.basicOpen (homogeneousSubmodule ι ℂ) (X i)).ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    rw [← hf, Category.assoc]
    letI : SmoothOfRelativeDimension d (g ≫ projectiveToComplex ι) := hs
    have H : SmoothOfRelativeDimension (0 + d) (e.hom ≫ g ≫ projectiveToComplex ι) := inferInstance
    simpa only [zero_add] using H

private lemma projective_noetherian : IsNoetherian (ProjectiveSpace ι) := by
  let U := projectiveCoordCover (ι := ι) (K := ℂ)
  letI : Finite U.openCover.I₀ := inferInstanceAs (Finite ι)
  letI (i : U.openCover.I₀) : IsAffine (U.openCover.X i) :=
    Scheme.isAffine_affineOpenCover _ U i
  refine (isNoetherian_iff_of_finite_affine_openCover (𝒰 := U.openCover)).mpr ?_
  intro i
  change ι at i
  change IsNoetherianRing Γ(Spec (CommRingCat.of (Away (homogeneousSubmodule ι ℂ) (X i))), ⊤)
  letI := chartAlgebra (X i : MvPolynomial ι ℂ)
  let e := (chartEquiv (K := ℂ) i).toRingEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of (Away (homogeneousSubmodule ι ℂ) (X i)))).symm.commRingCatIsoToRingEquiv
  exact isNoetherianRing_of_ringEquiv _ e

private lemma projective_reduced : AlgebraicGeometry.IsReduced (ProjectiveSpace ι) := by
  let U := projectiveCoordCover (ι := ι) (K := ℂ)
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨i, y, rfl⟩ := U.openCover.exists_eq x
  change ι at i
  letI := chartAlgebra (X i : MvPolynomial ι ℂ)
  let R := Away (homogeneousSubmodule ι ℂ) (X i)
  letI : _root_.IsReduced R := isReduced_of_injective (chartEquiv (K := ℂ) i).symm.toRingHom
    (chartEquiv (K := ℂ) i).symm.injective
  haveI : AlgebraicGeometry.IsReduced (U.openCover.X i) := inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R)))
  let g := U.openCover.f i
  letI : IsOpenImmersion g := U.openCover.map_prop i
  exact isReduced_of_injective (g.stalkMap y).hom
    (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv.injective

end ProjectiveProperties


section PencilIdentification

open HomogeneousLocalization

variable {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
  (v : {i : Fin (n + 1) // i ≠ k} → ℂ)
  (j : {i : Fin (n + 1) // i ≠ k}) (hp : p k ≠ 0) (hj : v j ≠ 0)

private lemma pencilEmbedding_ker :
    (pencilEmbedding p k v j hp hj).ker = pencilLine p k v := by
  letI : AlgebraicGeometry.IsReduced (ProjectiveSpace Bool) := projective_reduced Bool
  let f := pencilEmbedding p k v j hp hj
  have h := Scheme.IdealSheafData.map_vanishingIdeal f ⊤
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  rw [h]
  congr 1
  apply SetLike.coe_injective
  change closure (f '' Set.univ) = _
  rw [Set.image_univ, pencilEmbedding_range,
    (linearLocus {p, liftDirection k v}).isClosed.closure_eq]

private noncomputable def pencilIso :
    ProjectiveSpace Bool ≅ (pencilLine p k v).subscheme := by
  let q := pencilEmbedding p k v j hp hj
  let g := (pencilLine p k v).subschemeι
  letI : IsClosedImmersion q := projMap_closed_of_gradedSection (pencilQS p k v j hp hj)
  have H : g.ker = q.ker := (Scheme.IdealSheafData.ker_subschemeι _).trans
    (pencilEmbedding_ker p k v j hp hj).symm
  letI := IsClosedImmersion.isIso_lift g q H
  exact asIso (IsClosedImmersion.lift g q H.le)

private lemma pencilIso_fac :
    (pencilIso p k v j hp hj).hom ≫ (pencilLine p k v).subschemeι =
      pencilEmbedding p k v j hp hj :=
  IsClosedImmersion.lift_fac _ _ _

private lemma pencilEmbedding_toComplex :
    pencilEmbedding p k v j hp hj ≫ projectiveToComplex (Fin (n + 1)) =
      projectiveToComplex Bool := by
  let U := projectiveCoordCover (ι := Bool) (K := ℂ)
  apply U.openCover.hom_ext
  intro b
  change Bool at b
  let q := pencilQ p k v j
  let s := pencilS p k j
  have hs (a : Bool) : q (s (X a)) = X a := DFunLike.congr_fun (pencilQS p k v j hp hj) _
  let a := s (X b)
  have ha : a ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1 := s.map_mem (coord_mem b)
  have hf : ∀ {x : MvPolynomial (Fin (n + 1)) ℂ} (hx : x ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1)
      (b' : Bool) (H : q x = X b'),
      Proj.awayι _ (X b') (coord_mem b') Nat.one_pos ≫ pencilEmbedding p k v j hp hj ≫
        projectiveToComplex (Fin (n + 1)) =
      Proj.awayι _ (X b') (coord_mem b') Nat.one_pos ≫ projectiveToComplex Bool := by
    intro x hx b' H
    have hc : Proj.awayι _ (q x) (q.map_mem hx) Nat.one_pos ≫ pencilEmbedding p k v j hp hj ≫
        projectiveToComplex (Fin (n + 1)) =
      Proj.awayι _ (q x) (q.map_mem hx) Nat.one_pos ≫ projectiveToComplex Bool := by
      rw [← Category.assoc, pencilEmbedding, Proj.awayι_comp_map, Category.assoc]
      rw [show Proj.awayι (homogeneousSubmodule (Fin (n + 1)) ℂ) x hx Nat.one_pos ≫
          projectiveToComplex (Fin (n + 1)) =
        Spec.map (CommRingCat.ofHom (chartCoeff x)) from awayι_toField x hx Nat.one_pos,
        show Proj.awayι (homogeneousSubmodule Bool ℂ) (q x) (q.map_mem hx) Nat.one_pos ≫
          projectiveToComplex Bool =
        Spec.map (CommRingCat.ofHom (chartCoeff (q x))) from awayι_toField _ _ _,
        ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro t
      change Away.map q x (chartCoeff x t) = chartCoeff (q x) t
      rw [chartCoeff_mk x hx, Away.map_mk q x hx, chartCoeff_mk (q x) (q.map_mem hx)]
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk, Away.val_mk, pencilQ_C]
      all_goals exact hx
    have htrans (y : MvPolynomial Bool ℂ) (hy : y ∈ homogeneousSubmodule Bool ℂ 1) (E : q x = y) :
        Proj.awayι _ y hy Nat.one_pos ≫ pencilEmbedding p k v j hp hj ≫
          projectiveToComplex (Fin (n + 1)) =
        Proj.awayι _ y hy Nat.one_pos ≫ projectiveToComplex Bool := by
      subst y
      exact hc
    exact htrans (X b') (coord_mem b') H
  exact hf ha b (hs b)

end PencilIdentification
section ProjectionFiber
variable {K α β δ : Type} [Field K] [DecidableEq α] [Unique δ]
variable (e : β → α) (k : α) (hk : ∀ b, e b ≠ k) (r : {a : α // a ≠ k} → β)
  (he : ∀ a, e (r a) = a.val) (w : β → K) (w' : α → K) (hw : ∀ b, w' (e b) = w b)

private noncomputable def affineLineQ : MvPolynomial α K →+* MvPolynomial δ K :=
  eval₂Hom C fun a ↦ if a = k then X default else C (w' a)

include hk he hw in
set_option maxHeartbeats 600000 in
private lemma affineLine_isFiber :
    IsPullback (Spec.map (CommRingCat.ofHom (affineLineQ k w' (δ := δ))))
      (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial δ K)))
      (Spec.map (CommRingCat.ofHom (rename e (R := K)).toRingHom))
      (Spec.map (CommRingCat.ofHom (eval w))) := by
  let R := CommRingCat.of (MvPolynomial β K)
  let A := CommRingCat.of (MvPolynomial α K)
  let B := CommRingCat.of (MvPolynomial δ K)
  let T := CommRingCat.of K
  let i : R ⟶ A := CommRingCat.ofHom (rename e).toRingHom
  let a : R ⟶ T := CommRingCat.ofHom (eval w)
  let q : A ⟶ B := CommRingCat.ofHom (affineLineQ k w' (δ := δ))
  let c : T ⟶ B := CommRingCat.ofHom C
  have hqC (x : K) : q.hom (C x) = C x := by
    change affineLineQ k w' (C x) = _
    exact eval₂Hom_C _ _ _
  have hqX (x : α) : q.hom (X x) = if x = k then X default else C (w' x) :=
    by
      change affineLineQ k w' (δ := δ) (X x) = _
      unfold affineLineQ
      rw [eval₂Hom_X']
  have hcomm : i ≫ q = a ≫ c := by
    apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro x
      change q.hom (rename e (C x)) = C (eval w (C x))
      rw [rename_C, hqC, eval_C]
    · intro b
      change q.hom (rename e (X b)) = C (eval w (X b))
      rw [rename_X, hqX, if_neg (hk b), hw, eval_X]
  change IsPullback (Spec.map q) (Spec.map c) (Spec.map i) (Spec.map a)
  refine isPullback_SpecMap_of_isPushout i a q c (IsPushout.of_isColimit'
    (show CommSq i a q c from ⟨hcomm⟩) ?_)
  refine PushoutCocone.isColimitAux' (PushoutCocone.mk q c hcomm) ?_
  intro s
  let l : B ⟶ s.pt := CommRingCat.ofHom (eval₂Hom s.inr.hom (fun _ : δ ↦ s.inl.hom (X k)))
  have hlC (x : K) : l.hom (C x) = s.inr.hom x := eval₂Hom_C _ _ _
  have hlX (x : δ) : l.hom (X x) = s.inl.hom (X k) := eval₂Hom_X' _ _ _
  have hs (z : MvPolynomial β K) : s.inl.hom (rename e z) = s.inr.hom (eval w z) :=
    congrArg (fun m : R ⟶ s.pt ↦ m.hom z) s.condition
  refine ⟨l, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro x
      change l.hom (q.hom (C x)) = _
      rw [hqC, hlC]
      simpa using (hs (C x)).symm
    · intro x
      change l.hom (q.hom (X x)) = _
      rw [hqX]
      split
      · rename_i hx
        rw [hlX, hx]
      · rename_i hx
        rw [hlC]
        have H := hs (X (r ⟨x, hx⟩))
        rw [eval_X, rename_X, ← hw, he] at H
        exact H.symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hlC
  · intro m hm hm'
    apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro x
      exact (congrArg (fun z : T ⟶ s.pt ↦ z.hom x) hm').trans (hlC x).symm
    · intro x
      have H := congrArg (fun z : A ⟶ s.pt ↦ z.hom (X k)) hm
      change m.hom (q.hom (X k)) = _ at H
      rw [hqX, if_pos rfl] at H
      rw [Unique.eq_default x]
      exact H.trans (hlX default).symm

end ProjectionFiber

section PencilChart

open HomogeneousLocalization

private instance pencilChartUnique : Unique {b : Bool // b ≠ true} where
  default := ⟨false, by decide⟩
  uniq b := by
    rcases b with ⟨b, h⟩
    cases b
    · rfl
    · exact (h rfl).elim

noncomputable local instance : Algebra ℂ (Away (homogeneousSubmodule Bool ℂ) (X true)) :=
  chartAlgebra (X true : MvPolynomial Bool ℂ)

variable {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
  (v : {i : Fin (n + 1) // i ≠ k} → ℂ)
  (j : {i : Fin (n + 1) // i ≠ k}) (hp : p k ≠ 0) (hj : v j ≠ 0)

private def centerFreeCoord : FullCoords j.val := ⟨k, Ne.symm j.property⟩

private lemma dirInFull_ne (a : DirectionCoords k j) :
    dirInFull k j a ≠ centerFreeCoord k j :=
  fun h ↦ a.val.property (congrArg Subtype.val h)

private lemma dirInFull_fullToDir (a : {i : FullCoords j.val // i.val ≠ k}) :
    dirInFull k j (fullToDir k j a) = a.val :=
  Subtype.ext rfl

private noncomputable def projectionWeight (a : FullCoords j.val) : ℂ :=
  if h : a.val = k then 0 else v ⟨a.val, h⟩ / v j

private lemma projectionWeight_dir (a : DirectionCoords k j) :
    projectionWeight k v j (dirInFull k j a) = v a.val / v j :=
  dif_neg a.val.property

private lemma shearVar_free :
    shearVar k (centerWeight p k) k = X k := by
  simp [shearVar, centerWeight]

include hp hj in
private lemma pencilQ_shear_j :
    pencilQ p k v j (shearVar k (centerWeight p k) j.val) = X true :=
  (congrArg (pencilQ p k v j) (shearVar_centered p k j)).trans
    (pencilQ_centered_j p k v j hp hj)

private noncomputable def pencilChartQ :
    MvPolynomial (FullCoords j.val) ℂ →+* MvPolynomial {b : Bool // b ≠ true} ℂ :=
  affineLineQ (centerFreeCoord k j) (projectionWeight k v j)

include hp hj in
private lemma pencilChartQ_eq :
    pencilChartQ k v j =
      ((chartEquiv (K := ℂ) true).symm.toRingHom.comp
        (normalizedMap (pencilQ p k v j) (pencilQ_shear_j p k v j hp hj))).comp
        (centerChartEquiv p k j).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [pencilChartQ, affineLineQ, eval₂Hom_C]
    change C c = (chartEquiv true).symm
      (normalizedMap (pencilQ p k v j) (pencilQ_shear_j p k v j hp hj)
        (centerChartEquiv p k j (C c)))
    rw [centerChartEquiv_C, chartCoeff_mk _ (shearVar_mem p k j.val), normalizedMap_mk,
      chartEquiv_symm_mk, pencilQ_C]
    exact (aeval_C _ _).symm
  · intro a
    rw [pencilChartQ, affineLineQ, eval₂Hom_X']
    change (if a = centerFreeCoord k j then X default else C (projectionWeight k v j a)) =
      (chartEquiv true).symm
        (normalizedMap (pencilQ p k v j) (pencilQ_shear_j p k v j hp hj)
          (centerChartEquiv p k j (X a)))
    rw [centerChartEquiv_X, normalizedMap_mk, chartEquiv_symm_mk]
    by_cases ha : a.val = k
    · have h : a = centerFreeCoord k j := Subtype.ext ha
      subst a
      rw [if_pos rfl, show (centerFreeCoord k j).val = k from rfl, shearVar_free, pencilQ_Xk p k v j hp]
      change X default = aeval (normalizeVar true) (X false)
      rw [aeval_X]
      rfl
    · have h : a ≠ centerFreeCoord k j := fun E ↦ ha (congrArg Subtype.val E)
      let i : {i : Fin (n + 1) // i ≠ k} := ⟨a.val, ha⟩
      rw [if_neg h, show shearVar k (centerWeight p k) a.val = centeredCoord p k i from shearVar_centered p k i,
        pencilQ_centered p k v j hp i, projectionWeight, dif_neg ha, forgetK, map_mul,
        aeval_C]
      rw [show (aeval (normalizeVar true)) (X true : MvPolynomial Bool ℂ) = 1 from forgetK_X_k true]
      simp [i]

include hp hj in
private lemma pencilChart_comm :
    polynomialChartι (K := ℂ) true ≫ pencilEmbedding p k v j hp hj =
      Spec.map (CommRingCat.ofHom (pencilChartQ k v j)) ≫ centerChartι p k j := by
  let q := pencilQ p k v j
  let x := shearVar k (centerWeight p k) j.val
  let hx := shearVar_mem p k j.val
  have aux (y : MvPolynomial Bool ℂ) (hy : y ∈ homogeneousSubmodule Bool ℂ 1) (E : q x = y) :
      Proj.awayι _ y hy Nat.one_pos ≫ pencilEmbedding p k v j hp hj =
        Spec.map (CommRingCat.ofHom (normalizedMap q E)) ≫ Proj.awayι _ x hx Nat.one_pos := by
    subst y
    exact Proj.awayι_comp_map q _ Nat.one_pos x hx
  rw [polynomialChartι, Category.assoc, aux (X true) (coord_mem true) (pencilQ_shear_j p k v j hp hj),
    centerChartι, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  change _ = (pencilChartQ k v j).comp (centerChartEquiv p k j).symm.toRingHom
  rw [pencilChartQ_eq p k v j hp hj]
  apply RingHom.ext
  intro t
  change (chartEquiv true).symm (normalizedMap q _ t) =
    (chartEquiv true).symm (normalizedMap (pencilQ p k v j) _
      (centerChartEquiv p k j ((centerChartEquiv p k j).symm t)))
  rw [RingEquiv.apply_symm_apply]

end PencilChart

section ProjectionGlue

variable {X Y L A D S LA : Scheme}
  {f : X ⟶ Y} {g : L ⟶ Y} {i : A ⟶ Y} {π : A ⟶ D}
  {j : LA ⟶ L} {q : LA ⟶ A} {u : LA ⟶ S} {w : S ⟶ D}
  {s : Y ⟶ S} {a : D ⟶ S}

private lemma smooth_on_pencil_chart (W : Y.Opens)
    (r : (f ⁻¹ᵁ W).toScheme ⟶ A) (hr : r ≫ i = (f ⁻¹ᵁ W).ι ≫ f)
    (hπ : π ≫ a = i ≫ s) (hw : w ≫ a = 𝟙 S)
    (Hchart : IsPullback q j i g) (Hfiber : IsPullback q u π w)
    (d : ℕ) [SmoothOfRelativeDimension d (pullback.snd (r ≫ π) w)] :
    SmoothOfRelativeDimension d
      (((pullback.fst f g ≫ f) ⁻¹ᵁ W).ι ≫ pullback.fst f g ≫ f ≫ s) := by
  let U := f ⁻¹ᵁ W
  let F := pullback.fst f g
  let V := F ⁻¹ᵁ U
  let l := F ∣_ U
  let m := V.ι ≫ pullback.snd f g
  have Houter : IsPullback l m (r ≫ i) g := by
    rw [hr]
    exact (isPullback_morphismRestrict F U).paste_vert (IsPullback.of_hasPullback f g)
  let β : V.toScheme ⟶ LA :=
    Hchart.lift (l ≫ r) m (by simpa only [Category.assoc] using Houter.w)
  have hβ : β ≫ q = l ≫ r := Hchart.lift_fst _ _ _
  have hβ' : β ≫ j = m := Hchart.lift_snd _ _ _
  have H : IsPullback l β r q :=
    IsPullback.of_bot (hβ'.symm ▸ Houter) hβ.symm Hchart
  have HF := H.paste_vert Hfiber
  have heq : V.ι ≫ F ≫ f ≫ s = β ≫ u := by
    calc
      _ = l ≫ r ≫ π ≫ a := by
        rw [hπ, ← Category.assoc r i, hr, Category.assoc]
        exact (morphismRestrict_ι_assoc F U (f ≫ s)).symm
      _ = β ≫ u ≫ w ≫ a := by simpa only [Category.assoc] using HF.w_assoc a
      _ = _ := by rw [hw, Category.comp_id]
  have hs : SmoothOfRelativeDimension (0 + d)
      (HF.isoPullback.hom ≫ pullback.snd (r ≫ π) w) := inferInstance
  rw [HF.isoPullback_hom_snd] at hs
  change SmoothOfRelativeDimension d (V.ι ≫ F ≫ f ≫ s)
  rw [heq]
  simpa only [zero_add] using hs

end ProjectionGlue

open HomogeneousLocalization in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_483643.main := by
  intro n hn f hfComplex hfSurj p k hp hcritical
  suffices ∃ (d : ℕ) (g : MvPolynomial {i : Fin (n + 1) // i ≠ k} ℂ),
    g.IsHomogeneous d ∧ g ≠ 0 ∧
    ∀ v : {i : Fin (n + 1) // i ≠ k} → ℂ, v ≠ 0 → eval v g ≠ 0 →
      SmoothOfRelativeDimension 1 (pullback.fst f (pencilLine p k v).subschemeι ≫
        projectiveToComplex (Fin (n + 1))) by
    obtain ⟨d, g, hdeg, hg, hs⟩ := this
    exact ⟨d, g, hdeg, hg, fun v hv hvg ↦
      ⟨pencilPullback_nonempty hfSurj p k hp v, hs v hv hvg⟩⟩
  haveI : Nontrivial (Fin (n + 1)) :=
    Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne k
  let j' : {i : Fin (n + 1) // i ≠ k} := ⟨j, hj⟩
  suffices ∃ b : MvPolynomial {i : {i : Fin (n + 1) // i ≠ k} // i ≠ j'} ℂ,
    b ≠ 0 ∧ ∀ v : {i : Fin (n + 1) // i ≠ k} → ℂ, v j' ≠ 0 →
        eval (fun i : {i : {i : Fin (n + 1) // i ≠ k} // i ≠ j'} ↦ v i / v j') b ≠ 0 →
        SmoothOfRelativeDimension 1 (pullback.fst f (pencilLine p k v).subschemeι ≫
          projectiveToComplex (Fin (n + 1))) by
    obtain ⟨b, hb, hs⟩ := this
    obtain ⟨d, g, hd, hg, h⟩ := homogenize_for_chart j' b hb
    refine ⟨d, g, hd, hg, fun v _ hv ↦ ?_⟩
    obtain ⟨hvj, hvb⟩ := h v hv
    exact hs v hvj hvb
  let Y := ProjectiveSpace (Fin (n + 1))
  let s := projectiveToComplex (Fin (n + 1))
  let W : Y.Opens := Proj.basicOpen _ (centeredCoord p k j')
  let U := f ⁻¹ᵁ W
  let i := centerChartι p k j'
  letI : IsOpenImmersion i := centerChartι_isOpenImmersion p k j'
  have hi : i.opensRange = W := centerChartι_opensRange p k j'
  let E := IsOpenImmersion.isoOfRangeEq W.ι i
    (congrArg SetLike.coe (W.opensRange_ι.trans hi.symm))
  let r := (f ∣_ W) ≫ E.hom
  have hr : r ≫ i = U.ι ≫ f := by
    rw [Category.assoc, show E.hom ≫ i = W.ι from IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _]
    exact morphismRestrict_ι f W
  let π := Spec.map (CommRingCat.ofHom (rename (dirInFull k j') (R := ℂ)).toRingHom)
  let a := Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (DirectionCoords k j') ℂ)))
  have hπ : π ≫ a = i ≫ s := by
    rw [centerChartι_toComplex p k j']
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact rename_C _ _
  let sU := U.ι ≫ s
  letI : IsNoetherian Y := projective_noetherian (Fin (n + 1))
  letI : CompactSpace ↥U.toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set Y))
  letI : SmoothOfRelativeDimension n s := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using projective_smooth (Fin (n + 1))
  letI : SmoothOfRelativeDimension n sU := by
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) (U.ι ≫ s))
  have ht : (r ≫ π) ≫ a = sU := by
    rw [Category.assoc, hπ, ← Category.assoc r i, hr, Category.assoc, hfComplex]
  obtain ⟨b, hb, hgood⟩ := good_fibers_on_compact sU n (r ≫ π) ht
  have hd : n - Fintype.card (DirectionCoords k j') = 1 := by
    rw [card_subtype_ne _ j', card_subtype_ne _ k, Fintype.card_fin]
    omega
  refine ⟨b, hb, ?_⟩
  intro v hv hvg
  let g := pencilEmbedding p k v j' hp hv
  let J := polynomialChartι (K := ℂ) true
  letI : IsOpenImmersion J := polynomialChartι_isOpenImmersion true
  let q := Spec.map (CommRingCat.ofHom (pencilChartQ k v j'))
  have Hchart : IsPullback q J i g := by
    apply IsOpenImmersion.isPullback
    · exact pencilChart_comm p k v j' hp hv
    · rw [hi, show J.opensRange = _ from polynomialChartι_opensRange (K := ℂ) true]
      change Proj.map (pencilQ p k v j') _ ⁻¹ᵁ Proj.basicOpen _ (centeredCoord p k j') = _
      rw [Proj.map_preimage_basicOpen, pencilQ_centered_j p k v j' hp hv]
  let w : DirectionCoords k j' → ℂ := fun x ↦ v x.val / v j'
  let z := Spec.map (CommRingCat.ofHom (eval w))
  let c := Spec.map (CommRingCat.ofHom (C : ℂ →+* MvPolynomial {b : Bool // b ≠ true} ℂ))
  have Hz : z ≫ a = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact eval_C x
  have HF : IsPullback q c π z := by
    exact affineLine_isFiber (dirInFull k j') (centerFreeCoord k j') (dirInFull_ne k j')
      (fun x ↦ fullToDir k j' ⟨x.val, fun h ↦ x.property (Subtype.ext h)⟩)
      (fun x ↦ dirInFull_fullToDir k j' _) w (projectionWeight k v j')
      (projectionWeight_dir k v j')
  letI : SmoothOfRelativeDimension 1 (pullback.snd (r ≫ π) z) := by
    simpa only [hd] using hgood w hvg
  have hopen := smooth_on_pencil_chart W r hr hπ Hz Hchart HF 1
  letI : SmoothOfRelativeDimension 1 (g ≫ s) := by
    rw [pencilEmbedding_toComplex p k v j' hp hv]
    exact projective_smooth Bool
  have htotal := smooth_pullback_glue W hopen (fun x hx hxW ↦ by
    apply hcritical x
    have hxL : f x ∈ (linearLocus {p, liftDirection k v} : Set Y) :=
      (pencilEmbedding_range p k v j' hp hv) ▸ hx
    apply line_outside_chart p k hp v j' hv (f x) hxL
    exact Classical.not_not.mp hxW)
  let e := pencilIso p k v j' hp hv
  let G := (pencilLine p k v).subschemeι
  have H : IsPullback (pullback.fst f g) (pullback.snd f g ≫ e.hom) f G := by
    refine (IsPullback.of_hasPullback f g).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id] using (pencilIso_fac p k v j' hp hv).symm
  rw [← hfComplex, ← Category.assoc (pullback.fst f G) f,
    ← H.isoPullback_inv_fst, Category.assoc, Category.assoc]
  letI : SmoothOfRelativeDimension 1 (pullback.fst f g ≫ f ≫ s) := htotal
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
    (H.isoPullback.inv ≫ pullback.fst f g ≫ f ≫ s))
