import OMAStatements.S_mo_430816

/-
Crux. For every field k, every pair of finitely generated k-domains A and B,
every n : ℕ, and every injective integral k-algebra map g : k[X_0,...,X_(n-1)] → A,
write F = Frac(A), L = F(T), and K = Frac(B). For every k-algebra embedding
j : K → L such that some b : K satisfies j(b) ∉ F, if dim B < dim A + 1,
then there exists i : Fin n such that g(X_i), viewed in L through A → F → L,
is transcendental over j(K).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_430816
open scoped AlgebraicGeometry
open Function Set Order Polynomial

universe u

private lemma dim_integral_injective
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  classical
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  change Order.krullDim (PrimeSpectrum S) = Order.krullDim (PrimeSpectrum R)
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun p q hpq ↦ Ideal.IsIntegral.comap_lt_comap hpq)
  · rw [Order.krullDim]
    refine iSup_le fun l ↦ ?_
    obtain ⟨P, _, hP, hOver⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      l.head.asIdeal (⊥ : Ideal S) (by
        rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
    letI : P.IsPrime := hP
    haveI : P.LiesOver l.head.asIdeal := ⟨hOver.symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact (Order.le_krullDim_iff.mpr ⟨L, hL⟩)

private lemma dim_finiteType_eq
    (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg k A = n := by
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin n) k) A := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) k) A := ⟨hi⟩
  haveI : FaithfulSMul (MvPolynomial (Fin n) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  refine ⟨n, ?_, ?_⟩
  · rw [dim_integral_injective hg, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
  · rw [← trdeg_add_eq k (MvPolynomial (Fin n) k) (A := A),
      (trdeg_eq_zero : Algebra.trdeg (MvPolynomial (Fin n) k) A = 0), add_zero, MvPolynomial.trdeg_of_isDomain]
    simp

private lemma trdeg_fraction
    (k A F : Type u) [Field k] [CommRing A] [IsDomain A] [Field F]
    [Algebra k A] [Algebra A F] [Algebra k F] [IsScalarTower k A F]
    [IsFractionRing A F] :
    Algebra.trdeg k F = Algebra.trdeg k A := by
  haveI : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  rw [← trdeg_add_eq k A (A := F), (trdeg_eq_zero : Algebra.trdeg A F = 0), add_zero]

private lemma trdeg_ratFunc (k F : Type u) [Field k] [Field F] [Algebra k F] :
    Algebra.trdeg k (RatFunc F) = Algebra.trdeg k F + 1 := by
  rw [← trdeg_add_eq k F (A := RatFunc F)]
  congr 1
  rw [trdeg_fraction F (Polynomial F) (RatFunc F), Polynomial.trdeg_of_isDomain]

private lemma exists_transcendental_coordinate
    (k A K : Type u) [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra k K]
    {n : ℕ} (g : MvPolynomial (Fin n) k →ₐ[k] A) (hg : Injective g) (hgi : g.IsIntegral)
    (j : K →ₐ[k] RatFunc (FractionRing A))
    (hnt : ∃ b : K, ¬ ∃ c : FractionRing A, j b = RatFunc.C c)
    (hd : Algebra.trdeg k K < Algebra.trdeg k (RatFunc (FractionRing A))) :
    letI : Algebra K (RatFunc (FractionRing A)) := j.toRingHom.toAlgebra
    ∃ i : Fin n, Transcendental K
      (algebraMap A (RatFunc (FractionRing A)) (g (MvPolynomial.X i))) := by
  classical
  let F := FractionRing A
  let L := RatFunc F
  let N := MvPolynomial (Fin n) k
  letI : Algebra N A := g.toRingHom.toAlgebra
  haveI : IsScalarTower k N A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  haveI : Algebra.IsIntegral N A := ⟨hgi⟩
  letI : Algebra K L := j.toRingHom.toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  by_contra! h
  let C := algebraicClosure K L
  let cg : N →+* C := MvPolynomial.eval₂Hom
    ((algebraMap K C).comp (algebraMap k K))
    (fun i ↦ ⟨_, mem_algebraicClosure_iff.mpr (Classical.not_not.mp (h i))⟩)
  have hcg : (algebraMap C L).comp cg = (algebraMap A L).comp (algebraMap N A) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change algebraMap C L (cg (MvPolynomial.C x)) =
        algebraMap A L (g (algebraMap k N x))
      rw [show cg (MvPolynomial.C x) = algebraMap K C (algebraMap k K x) by exact MvPolynomial.eval₂Hom_C ..,
        g.commutes, ← IsScalarTower.algebraMap_apply K C L,
        ← IsScalarTower.algebraMap_apply k K L, ← IsScalarTower.algebraMap_apply k A L]
    · intro i
      simp [cg, C, N]
      rfl
  have hcinj : Injective cg := by
    intro x y hxy
    have heq : ((algebraMap C L).comp cg) x = ((algebraMap C L).comp cg) y :=
      congrArg (algebraMap C L) hxy
    rw [hcg] at heq
    apply hg
    change (algebraMap N A) x = (algebraMap N A) y
    apply IsFractionRing.injective A F
    apply (algebraMap F L).injective
    rw [← IsScalarTower.algebraMap_apply A F L, ← IsScalarTower.algebraMap_apply A F L]
    exact heq
  have hA : ∀ a : A, algebraMap A L a ∈ C := by
    intro a
    apply mem_algebraicClosure_iff.mpr
    have he : IsAlgebraic C (algebraMap A L a) :=
      (Algebra.IsIntegral.isIntegral (R := N) a).isAlgebraic.ringHom_of_comp_eq cg
        (algebraMap A L) hcinj hcg
    exact he.restrictScalars K
  have hF : ∀ c : F, RatFunc.C c ∈ C := by
    intro c
    obtain ⟨a, b, hb⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) c
    rw [← RatFunc.algebraMap_eq_C, ← hb, IsFractionRing.mk'_eq_div, map_div₀]
    change algebraMap F L (algebraMap A F a) / algebraMap F L (algebraMap A F b) ∈ C
    rw [← IsScalarTower.algebraMap_apply A F L, ← IsScalarTower.algebraMap_apply A F L]
    exact C.div_mem (hA a) (hA b)
  obtain ⟨b, hb⟩ := hnt
  let E := IntermediateField.adjoin F ({j b} : Set L)
  have hE : ∀ y : E, (y : L) ∈ C := by
    intro y
    refine IntermediateField.adjoin_le_subfield F ({j b} : Set L) (K := C.toSubfield) ?_ ?_ y.property
    · rintro _ ⟨c, rfl⟩
      exact hF c
    · rintro _ rfl
      exact C.algebraMap_mem b
  let e : E →+* C := (algebraMap E L).codRestrict C.toSubring hE
  letI : Algebra E C := e.toAlgebra
  haveI : IsScalarTower E C L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic E L := RatFunc.isAlgebraic_adjoin_simple_X' _ hb
  haveI : Algebra.IsAlgebraic C L := Algebra.IsAlgebraic.tower_top C (K := E)
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.trans K C L
  rw [← trdeg_add_eq k K (A := L), (trdeg_eq_zero : Algebra.trdeg K L = 0), add_zero] at hd
  exact (lt_irrefl _) hd

private lemma coordinate_cut
    (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    {n : ℕ} (g : MvPolynomial (Fin n) k →ₐ[k] A) (hg : Injective g) (hi : g.IsIntegral)
    (i : Fin n) (Q : Ideal A) [Q.IsPrime]
    (hm : (Q.comap (Polynomial.aeval (g (MvPolynomial.X i)) : k[X] →ₐ[k] A).toRingHom).IsMaximal) :
    ∃ (P : Ideal A), P ≤ Q ∧ P.IsPrime ∧ ringKrullDim (A ⧸ P) + 1 = n := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let N := MvPolynomial (Fin (n + 1)) k
    let d : k[X] →+* A := (Polynomial.aeval (g (MvPolynomial.X i)) : k[X] →ₐ[k] A).toRingHom
    let m := Q.comap d
    letI : m.IsMaximal := hm
    letI : Field (k[X] ⧸ m) := Ideal.Quotient.field m
    letI : Algebra N A := g.toRingHom.toAlgebra
    letI : Algebra.IsIntegral N A := ⟨hi⟩
    letI : FaithfulSMul N A := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
    let e : N ≃ₐ[k] MvPolynomial (Fin n) k[X] :=
      (MvPolynomial.renameEquiv k (finSuccEquiv' i)).trans (MvPolynomial.optionEquivRight k _)
    let φ : N →+* MvPolynomial (Fin n) (k[X] ⧸ m) :=
      (MvPolynomial.map (Ideal.Quotient.mk m)).comp e.toRingHom
    let p := RingHom.ker φ
    haveI : p.IsPrime := RingHom.ker_isPrime φ
    let q := Q.comap (algebraMap N A)
    haveI : q.IsPrime := Ideal.IsPrime.comap _
    haveI : Q.LiesOver q := ⟨rfl⟩
    have he : (g.toRingHom.comp e.symm.toRingHom).comp MvPolynomial.C = d := by
      apply Polynomial.ringHom_ext
      · intro c
        change g (e.symm (algebraMap k (MvPolynomial (Fin n) k[X]) c)) =
          (Polynomial.aeval (g (MvPolynomial.X i)) : k[X] →ₐ[k] A) (algebraMap k k[X] c)
        rw [e.symm.commutes, g.commutes, AlgHom.commutes]
      · have heX : e (MvPolynomial.X i) = MvPolynomial.C Polynomial.X := by
          change MvPolynomial.optionEquivRight k (Fin n)
            (MvPolynomial.rename (finSuccEquiv' i) (MvPolynomial.X i)) = _
          rw [MvPolynomial.rename_X, finSuccEquiv'_at, MvPolynomial.optionEquivRight_X_none]
        change g (e.symm (MvPolynomial.C Polynomial.X)) = d Polynomial.X
        rw [← heX, AlgEquiv.symm_apply_apply]
        simp [d]
    have hpq : p ≤ q := by
      intro a ha
      have hz : MvPolynomial.map (Ideal.Quotient.mk m) (e a) = 0 := ha
      have hcoef : ∀ j, MvPolynomial.coeff j (e a) ∈ m := by
        intro j
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] using
          congrArg (MvPolynomial.coeff j) hz
      change (algebraMap N A) a ∈ Q
      change g a ∈ Q
      rw [← e.symm_apply_apply a, ← MvPolynomial.support_sum_monomial_coeff (e a)]
      change (g.toRingHom.comp e.symm.toRingHom) _ ∈ Q
      rw [map_sum]
      apply Ideal.sum_mem
      intro j _
      rw [MvPolynomial.monomial_eq, map_mul]
      apply Ideal.mul_mem_right
      change ((g.toRingHom.comp e.symm.toRingHom).comp MvPolynomial.C)
        (MvPolynomial.coeff j (e a)) ∈ Q
      rw [he]
      exact hcoef j
    obtain ⟨P, hPQ, hP, hOver⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := q) Q hpq
    letI : P.IsPrime := hP
    have hp : p = P.comap (algebraMap N A) := hOver.1
    refine ⟨P, hPQ, hP, ?_⟩
    have hD : ringKrullDim (A ⧸ P) = ringKrullDim (N ⧸ p) := by
      rw [hp]
      exact dim_integral_injective Ideal.algebraMap_quotient_injective
    have hφ : Surjective φ :=
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp e.surjective
    let E := φ.quotientKerEquivOfSurjective hφ
    rw [hD, ringKrullDim_eq_of_ringEquiv E, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
open Function Set Polynomial TopologicalSpace Topology
open scoped TensorProduct

private lemma openPolynomialFieldMap
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    IsOpenMap (PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap k K))) := by
  let e : K[X] ≃ₐ[k] k[X] ⊗[k] K :=
    (polyEquivTensor k K).trans (Algebra.TensorProduct.comm k K k[X])
  have he : e.toRingHom.comp (Polynomial.mapRingHom (algebraMap k K)) =
      algebraMap k[X] (k[X] ⊗[k] K) := by
    apply Polynomial.ringHom_ext
    · intro a
      change e ((Polynomial.C a).map (algebraMap k K)) =
        algebraMap k[X] (k[X] ⊗[k] K) (Polynomial.C a)
      rw [Polynomial.map_C]
      change e (algebraMap k K[X] a) = _
      rw [e.commutes, IsScalarTower.algebraMap_apply k k[X] (k[X] ⊗[k] K)]
      rfl
    · change e ((Polynomial.X : k[X]).map (algebraMap k K)) =
        algebraMap k[X] (k[X] ⊗[k] K) Polynomial.X
      simp [e, Algebra.TensorProduct.algebraMap_apply]
  have hf : Polynomial.mapRingHom (algebraMap k K) =
      e.symm.toRingHom.comp (algebraMap k[X] (k[X] ⊗[k] K)) := by
    apply RingHom.ext
    intro p
    change (Polynomial.mapRingHom (algebraMap k K)) p = e.symm _
    have he' : e ((Polynomial.mapRingHom (algebraMap k K)) p) = _ :=
      DFunLike.congr_fun he p
    rw [← he', AlgEquiv.symm_apply_apply]
  rw [hf, PrimeSpectrum.comap_comp]
  exact PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field.comp
    (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).isOpenMap

private lemma prime_at_closed_coordinate
    (k B S : Type*) [Field k] [CommRing B] [IsDomain B] [CommRing S] [IsDomain S]
    [Algebra k B] [Algebra k S] [Algebra.FiniteType k B] [Algebra.FiniteType k S]
    (f : B →ₐ[k] S) (s : S)
    (hinj : Injective (Polynomial.eval₂RingHom f.toRingHom s)) :
    ∃ q : PrimeSpectrum S, PrimeSpectrum.comap f.toRingHom q = ⊥ ∧
      (q.asIdeal.comap (Polynomial.aeval s : k[X] →ₐ[k] S).toRingHom).IsMaximal := by
  classical
  let g : B[X] →+* S := Polynomial.eval₂RingHom f.toRingHom s
  letI : Algebra B[X] S := g.toAlgebra
  haveI : IsScalarTower k B[X] S := IsScalarTower.of_algebraMap_eq' <| by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k B B[X]]
    change algebraMap k S a = (Polynomial.eval₂RingHom f.toRingHom s) (Polynomial.C (algebraMap k B a))
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (f.commutes a).symm
  haveI : Algebra.FiniteType B[X] S := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Algebra.FinitePresentation B[X] S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hc := PrimeSpectrum.isConstructible_range_comap
    (RingHom.finitePresentation_algebraMap.mpr (inferInstance : Algebra.FinitePresentation B[X] S))
  change IsConstructible (Set.range (PrimeSpectrum.comap g)) at hc
  have hbot : (⊥ : PrimeSpectrum B[X]) ∈ Set.range (PrimeSpectrum.comap g) := by
    refine ⟨⊥, ?_⟩
    apply PrimeSpectrum.ext
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  have hD : ∃ p : B[X], p ≠ 0 ∧ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum B[X])) ⊆
      Set.range (PrimeSpectrum.comap g) := by
    obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hc
    rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet] at hbot
    obtain ⟨C, hC, hCbot⟩ := Set.mem_iUnion₂.mp hbot
    have hCzero : Set.range C.g ⊆ ({0} : Set B[X]) := by
      simpa [PrimeSpectrum.mem_zeroLocus] using hCbot.1
    refine ⟨C.f, ?_, ?_⟩
    · simpa [PrimeSpectrum.mem_zeroLocus] using hCbot.2
    · intro z hz
      rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet]
      refine Set.mem_iUnion₂.mpr ⟨C, hC, ?_, ?_⟩
      · rw [PrimeSpectrum.mem_zeroLocus]
        exact hCzero.trans (by simp)
      · simpa [PrimeSpectrum.mem_zeroLocus] using hz
  obtain ⟨p, hp, hD⟩ := hD
  let K := FractionRing B
  let pK : K[X] := p.map (algebraMap B K)
  have hpK : pK ≠ 0 := fun hh ↦ hp (Polynomial.map_injective _ (IsFractionRing.injective B K) (by simpa using hh))
  let D := (PrimeSpectrum.basicOpen pK : Set (PrimeSpectrum K[X]))
  have hnon : D.Nonempty := ⟨⊥, by simpa [D, PrimeSpectrum.mem_basicOpen] using hpK⟩
  let ρ : PrimeSpectrum K[X] → PrimeSpectrum k[X] :=
    PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap k K))
  have hopen : IsOpen (ρ '' D) := openPolynomialFieldMap k K _ (PrimeSpectrum.basicOpen pK).isOpen
  have hclosed : ∃ y ∈ ρ '' D, IsClosed ({y} : Set (PrimeSpectrum k[X])) := by
    obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints
      (hnon.image ρ) hopen.isLocallyClosed
    exact ⟨y, hy, hy'⟩
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hclosed
  let zB := PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap B K)) z
  have hzB : zB ∈ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum B[X])) := hz
  obtain ⟨q, hq⟩ := hD hzB
  have hqb : q.asIdeal.comap g = zB.asIdeal := congrArg PrimeSpectrum.asIdeal hq
  refine ⟨q, ?_, ?_⟩
  · apply PrimeSpectrum.ext
    have he : g.comp Polynomial.C = f.toRingHom := Polynomial.eval₂RingHom_comp_C _ _
    change q.asIdeal.comap f.toRingHom = ⊥
    rw [← he, ← Ideal.comap_comap, hqb]
    have hcomp : (Polynomial.mapRingHom (algebraMap B K)).comp Polynomial.C =
        (Polynomial.C : K →+* K[X]).comp (algebraMap B K) := by ext b; simp
    change (z.asIdeal.comap (Polynomial.mapRingHom (algebraMap B K))).comap
      Polynomial.C = ⊥
    rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap]
    have ht : z.asIdeal.comap (Polynomial.C : K →+* K[X]) = ⊥ :=
      congrArg PrimeSpectrum.asIdeal
        (Subsingleton.elim (PrimeSpectrum.comap (Polynomial.C : K →+* K[X]) z) ⊥)
    rw [ht, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective B K)
  · have he : g.comp (Polynomial.mapRingHom (algebraMap k B)) =
        (Polynomial.aeval s : k[X] →ₐ[k] S).toRingHom := by
      apply Polynomial.ringHom_ext <;> simp [g]
    rw [← he, ← Ideal.comap_comap, hqb]
    change ((z.asIdeal.comap (Polynomial.mapRingHom (algebraMap B K))).comap
      (Polynomial.mapRingHom (algebraMap k B))).IsMaximal
    rw [Ideal.comap_comap]
    have hmap : (Polynomial.mapRingHom (algebraMap B K)).comp
        (Polynomial.mapRingHom (algebraMap k B)) = Polynomial.mapRingHom (algebraMap k K) := by
      apply Polynomial.ringHom_ext <;> simp [IsScalarTower.algebraMap_apply k B K]
    rw [hmap]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (ρ z)).mp hy

private lemma find_prime_slice
    (k A B S : Type u) [Field k] [CommRing A] [CommRing B] [CommRing S]
    [IsDomain A] [IsDomain B] [IsDomain S] [Algebra k A] [Algebra k B] [Algebra k S]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.FiniteType k S]
    (a : A →ₐ[k] S) (f : B →ₐ[k] S) (l : S →ₐ[k] RatFunc (FractionRing A))
    (ha : ∀ z, l (a z) = algebraMap A (RatFunc (FractionRing A)) z)
    (hf : Injective (l.comp f))
    (hnt : ∃ b : B, ¬ ∃ c : FractionRing A, l (f b) = RatFunc.C c)
    (hd : ringKrullDim B < ringKrullDim A + 1) :
    ∃ (q : PrimeSpectrum S) (P : Ideal A),
      PrimeSpectrum.comap f.toRingHom q = ⊥ ∧
      P ≤ q.asIdeal.comap a.toRingHom ∧ P.IsPrime ∧
      ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  classical
  let L := RatFunc (FractionRing A)
  let K := FractionRing B
  let j : K →ₐ[k] L := IsFractionRing.liftAlgHom hf
  have hj (b : B) : j (algebraMap B K b) = l (f b) := by simp [j]
  have hnt' : ∃ b : K, ¬ ∃ c : FractionRing A, j b = RatFunc.C c := by
    obtain ⟨b, hb⟩ := hnt
    exact ⟨algebraMap B K b, fun ⟨c, hc⟩ ↦ hb ⟨c, (hj b).symm.trans hc⟩⟩
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin n) k) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) k) A := ⟨hi⟩
  have hA : ringKrullDim A = n := by
    rw [dim_integral_injective hg, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
  obtain ⟨m, hm, ht⟩ := dim_finiteType_eq k A
  obtain ⟨r, hr, htr⟩ := dim_finiteType_eq k B
  have hd' : Algebra.trdeg k K < Algebra.trdeg k L := by
    rw [trdeg_fraction k B K, show Algebra.trdeg k L = Algebra.trdeg k (FractionRing A) + 1
      from trdeg_ratFunc k _, trdeg_fraction k A (FractionRing A), ht, htr]
    rw [hm, hr] at hd
    exact_mod_cast hd
  letI : Algebra K L := j.toRingHom.toAlgebra
  obtain ⟨i, trans⟩ := exists_transcendental_coordinate k A K g hg hi j hnt' hd'
  let s := a (g (MvPolynomial.X i))
  let e : B[X] →+* S := Polynomial.eval₂RingHom f.toRingHom s
  have he : l.toRingHom.comp e =
      (Polynomial.aeval (l s) : K[X] →ₐ[K] L).toRingHom.comp
        (Polynomial.mapRingHom (algebraMap B K)) := by
    apply Polynomial.ringHom_ext
    · intro b
      change l (Polynomial.eval₂RingHom f.toRingHom s (Polynomial.C b)) =
        (Polynomial.aeval (l s) : K[X] →ₐ[K] L) ((Polynomial.C b).map (algebraMap B K))
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.map_C, Polynomial.aeval_C]
      exact (hj b).symm
    · simp [e]
  have heinj : Injective e := by
    have he' : Injective (l.toRingHom.comp e) := by
      rw [he]
      exact (transcendental_iff_injective.mp (show Transcendental K (l s) from
        (ha _).symm ▸ trans)).comp (Polynomial.map_injective _ (IsFractionRing.injective B K))
    intro p q hpq
    exact he' (congrArg l hpq)
  obtain ⟨q, hq, hmax⟩ := prime_at_closed_coordinate k B S f s heinj
  let Q := q.asIdeal.comap a.toRingHom
  haveI : Q.IsPrime := Ideal.IsPrime.comap _
  have hmax' : (Q.comap (Polynomial.aeval (g (MvPolynomial.X i)) :
      k[X] →ₐ[k] A).toRingHom).IsMaximal := by
    change (Ideal.comap _ (q.asIdeal.comap a.toRingHom)).IsMaximal
    rw [Ideal.comap_comap]
    convert hmax using 2
    apply Polynomial.ringHom_ext <;> simp [s]
  obtain ⟨P, hP, hprime, hdim⟩ := coordinate_cut k A g hg hi i Q hmax'
  exact ⟨q, P, hq, hP, hprime, hA ▸ hdim⟩

open Topology TopologicalSpace Opposite

private noncomputable def chartMap (k : Type u) [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (U : Y.Opens) :
    CommRingCat.of k ⟶ Γ(Y,U) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U (by simp)

private lemma chartFiniteType (k : Type u) [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {U : Y.Opens}
    (hU : IsAffineOpen U) : (chartMap k f U).hom.FiniteType := by
  rw [chartMap, CommRingCat.hom_comp]
  exact (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
    (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)

private noncomputable def chartFieldMap (k : Type u) [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) : CommRingCat.of k ⟶ Y.functionField :=
  haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  chartMap k f ⊤ ≫ Y.germToFunctionField ⊤

private lemma chartRingDim (k : Type u) [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {U : Y.Opens}
    (hU : IsAffineOpen U) [Nonempty U] :
    ∃ n : ℕ, ringKrullDim Γ(Y,U) = n ∧
      letI : Algebra k Y.functionField :=
        (chartFieldMap k f).hom.toAlgebra
      Algebra.trdeg k Y.functionField = n := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  letI : Algebra k Γ(Y,U) := (chartMap k f U).hom.toAlgebra
  haveI : Algebra.FiniteType k Γ(Y,U) := chartFiniteType k f hU
  letI : Algebra k Y.functionField :=
    (chartFieldMap k f).hom.toAlgebra
  haveI : IsScalarTower k Γ(Y,U) Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    change (chartMap k f ⊤ ≫ Y.germToFunctionField ⊤).hom =
      (chartMap k f U ≫ Y.germToFunctionField U).hom
    congr 1
    have hm : Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
        Y.germToFunctionField U = Y.germToFunctionField ⊤ :=
      Y.presheaf.germ_res _ _ _
    have he := f.appLE_map_assoc (U := ⊤) (V := ⊤) (V' := U)
      (by simp) (homOfLE (show U ≤ ⊤ from le_top)).op (Y.germToFunctionField U)
    rw [hm] at he
    exact (Category.assoc _ _ _).trans ((congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·) he).trans
      (Category.assoc _ _ _).symm)
  haveI := functionField_isFractionRing_of_isAffineOpen Y U hU
  obtain ⟨n, hd, ht⟩ := dim_finiteType_eq k Γ(Y,U)
  refine ⟨n, hd, ?_⟩
  change Algebra.trdeg k Y.functionField = _
  rw [trdeg_fraction k Γ(Y,U) Y.functionField, ht]

private lemma chartDim (k : Type u) [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {U : Y.Opens}
    (hU : IsAffineOpen U) [Nonempty U] :
    topologicalKrullDim Y = ringKrullDim Γ(Y,U) := by
  obtain ⟨n, hd, hn⟩ := chartRingDim k f hU
  apply le_antisymm
  · rw [hd]
    change Order.krullDim (IrreducibleCloseds Y) ≤ _
    rw [Order.krullDim]
    refine iSup_le fun l ↦ ?_
    obtain ⟨y, hy⟩ := l.head.isIrreducible.nonempty
    let j := Y.affineCover.f (Y.affineCover.idx y)
    let V := j.opensRange
    have hV : IsAffineOpen V := isAffineOpen_opensRange j
    obtain ⟨z, hz⟩ := Y.affineCover.covers y
    haveI : Nonempty V := ⟨⟨y, ⟨z, hz⟩⟩⟩
    obtain ⟨m, hdm, hm⟩ := chartRingDim k f hV
    have hnm : n = m := by exact_mod_cast hn.symm.trans hm
    let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding hV.fromSpec hV.fromSpec.isOpenEmbedding
    have hs : ∀ a, (hV.fromSpec ⁻¹' (l a : Set Y)).Nonempty := by
      intro a
      have hyV : y ∈ V := ⟨z, hz⟩
      obtain ⟨t, ht⟩ : y ∈ Set.range hV.fromSpec := by simpa using hyV
      refine ⟨t, ?_⟩
      change hV.fromSpec t ∈ (l a : Set Y)
      rw [ht]
      exact l.monotone (Fin.zero_le a) hy
    let l' := LTSeries.mk l.length (fun a ↦ e.symm ⟨l a, hs a⟩)
      (fun a b hab ↦ e.symm.strictMono (l.strictMono hab))
    have hle : (l'.length : WithBot ℕ∞) ≤ topologicalKrullDim (Spec Γ(Y,V)) :=
      Order.le_krullDim_iff.mpr ⟨l', rfl⟩
    rw [show topologicalKrullDim (Spec Γ(Y,V)) = ringKrullDim Γ(Y,V)
      from PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _, hdm, ← hnm] at hle
    exact hle
  · have h := hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.le.trans h

private lemma section_naturality {Y Z : Scheme.{u}} (f : Y ⟶ Z) (m : ℕ) :
    constantSection Y (m : Γ(Y,⊤)) ≫ AffineSpace.map (ULift.{u} Unit) f =
      f ≫ constantSection Z (m : Γ(Z,⊤)) := by
  apply AffineSpace.hom_ext
  · simp [constantSection]
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    simp [constantSection]

private lemma image_integral {Y W : Scheme.{u}} (j : Y ⟶ W)
    [QuasiCompact j] [IsIntegral Y] : IsIntegral j.image := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · have h := (IrreducibleSpace.isIrreducible_univ Y).image j.toImage j.toImage.continuous.continuousOn
    rw [Set.image_univ] at h
    have hh := h.closure
    rw [j.toImage.denseRange.closure_range] at hh
    exact (irreducibleSpace_def _).mpr hh
  · haveI : IsSchemeTheoreticallyDominant j.toImage := by
      constructor
      let U (V : W.affineOpens) : j.image.affineOpens :=
        ⟨j.imageι ⁻¹ᵁ V.1, V.2.preimage j.imageι⟩
      refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ ?_
      · exact j.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top W)
      · intro V
        rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
        exact (RingHom.injective_iff_ker_eq_bot _).mp (j.toImage_app_injective V)
    exact IsSchemeTheoreticallyDominant.isReduced j.toImage

private lemma chartMap_spec (k : Type u) [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) {U : Y.Opens} (hU : IsAffineOpen U) :
    Spec.map (chartMap k f U) = hU.fromSpec ≫ f := by
  simpa only [chartMap, Spec.map_comp, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU (by simp))

private lemma dominant_of_generic {Y Z : Scheme.{u}} [IrreducibleSpace Z]
    (f : Y ⟶ Z) (h : genericPoint Z ∈ Set.range f) : IsDominant f := by
  constructor
  rw [denseRange_iff_closure_range]
  exact Set.eq_univ_of_univ_subset (by
    rw [← (genericPoint_spec Z).def]
    exact closure_mono (Set.singleton_subset_iff.mpr h))

private lemma generic_of_dominant {Y Z : Scheme.{u}} [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : Y ⟶ Z) [IsDominant f] : f (genericPoint Y) = genericPoint Z :=
  ((genericPoint_spec Z).eq (by
    simpa [IsGenericPoint, Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec Y).image f.continuous)).symm

private lemma spec_dominant_injective {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    (f : A ⟶ B) (hf : Injective f) : IsDominant (Spec.map f) := by
  apply dominant_of_generic
  refine ⟨(⊥ : PrimeSpectrum B), ?_⟩
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  exact (RingHom.injective_iff_ker_eq_bot _).mp hf

private def algebraMorphism (k : Type u) [Field k] {R S : CommRingCat.{u}}
    (r : CommRingCat.of k ⟶ R) (s : CommRingCat.of k ⟶ S) (f : R ⟶ S)
    (h : Spec.map f ≫ Spec.map r = Spec.map s) :
    letI : Algebra k R := r.hom.toAlgebra
    letI : Algebra k S := s.hom.toAlgebra
    R →ₐ[k] S := by
  letI : Algebra k R := r.hom.toAlgebra
  letI : Algebra k S := s.hom.toAlgebra
  refine ⟨f.hom, ?_⟩
  rw [← Spec.map_comp] at h
  intro a
  exact congrArg (fun g : CommRingCat.of k ⟶ S ↦ g a) (Spec.map_injective h)

private lemma choose_chart {Y : Scheme.{u}} (V : Y.Opens) (y : Y) (hy : y ∈ V) :
    ∃ (U : Y.Opens), ∃ hU : IsAffineOpen U, y ∈ U ∧ U ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy V.isOpen
  exact ⟨U, hU, hyU, hUV⟩

private lemma image_from_affine (k : Type u) [Field k] {W X : Scheme.{u}}
    (w : W ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType w] [QuasiSeparatedSpace W]
    (H : Line W ⟶ X) (R : CommRingCat.{u}) [IsDomain R]
    (j : Spec R ⟶ W) [IsImmersion j] [LocallyOfFiniteType j]
    (hd : ringKrullDim R + 1 = topologicalKrullDim W)
    (hdom : IsDominant (AffineSpace.map (ULift.{u} Unit) j ≫ H)) :
    ∃ (W' : Scheme.{u}) (i : W' ⟶ W),
      IsIntegral W' ∧ IsClosedImmersion i ∧
      topologicalKrullDim W' + 1 = topologicalKrullDim W ∧
      IsDominant (AffineSpace.map (ULift.{u} Unit) i ≫ H) := by
  letI : IsIntegral j.image := image_integral j
  let V := j.toImage.opensRange
  let hV : IsAffineOpen V := isAffineOpen_opensRange j.toImage
  haveI : Nonempty V := ⟨⟨j.toImage (⊥ : PrimeSpectrum R), ⟨_, rfl⟩⟩⟩
  let e := IsOpenImmersion.isoOfRangeEq hV.fromSpec j.toImage (by
    rw [hV.range_fromSpec]; rfl)
  have hdim := chartDim k (j.imageι ≫ w) hV
  have he := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  refine ⟨j.image, j.imageι, inferInstance, inferInstance, ?_, ?_⟩
  · rw [hdim]
    change ringKrullDim Γ(j.image,V) + 1 = _
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec Γ(j.image,V)) + 1 = _
    rw [he]
    exact (congrArg (· + 1) (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R)).trans hd
  · haveI : IsDominant (AffineSpace.map (ULift.{u} Unit) j.toImage ≫
        (AffineSpace.map (ULift.{u} Unit) j.imageι ≫ H)) := by
      rw [← Category.assoc, ← AffineSpace.map_comp, j.toImage_imageι]
      exact hdom
    exact IsDominant.of_comp (AffineSpace.map (ULift.{u} Unit) j.toImage) _

theorem OMA.solution : type_of% @OMA.S_mo_430816.main := by
  classical
  intro k _ W X w x _ _ _ _ _ _ _ _ H hOver hDominant hEndpoints hDim
  letI := hDominant
  obtain ⟨U, hU, hηU, _⟩ := choose_chart (⊤ : W.Opens) (genericPoint W) trivial
  obtain ⟨V, hV, hηV, _⟩ := choose_chart (⊤ : X.Opens) (genericPoint X) trivial
  letI : Nonempty U := ⟨⟨_, hηU⟩⟩
  letI : Nonempty V := ⟨⟨_, hηV⟩⟩
  let A := Γ(W,U)
  let B := Γ(X,V)
  letI : Algebra k A := (chartMap k w U).hom.toAlgebra
  letI : Algebra k B := (chartMap k x V).hom.toAlgebra
  haveI : Algebra.FiniteType k A := chartFiniteType k w hU
  haveI : Algebra.FiniteType k B := chartFiniteType k x hV
  let T := Line (Spec A)
  let π : T ⟶ Spec A := T ↘ Spec A
  let Uline : T ⟶ Line W := AffineSpace.map (ULift Unit) hU.fromSpec
  haveI : IsOpenImmersion Uline :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map hU.fromSpec).flip inferInstance
  let G : T ⟶ X := Uline ≫ H
  haveI : IsDominant G := by
    haveI : IsDominant Uline :=
      ⟨Uline.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    infer_instance
  have hov : G ≫ x = π ≫ Spec.map (chartMap k w U) := by
    dsimp [G, Uline, π]
    rw [Category.assoc, hOver, AffineSpace.map_over_assoc, chartMap_spec k w hU]
  have hη : genericPoint T ∈ G ⁻¹ᵁ V := by
    change G (genericPoint T) ∈ V
    rwa [generic_of_dominant]
  obtain ⟨D, hD, hηD, hDV⟩ := choose_chart (G ⁻¹ᵁ V) (genericPoint T) hη
  letI : Nonempty D := ⟨⟨_, hηD⟩⟩
  let S := Γ(T,D)
  let σ := π ≫ Spec.map (chartMap k w U)
  letI : Algebra k S := (chartMap k σ D).hom.toAlgebra
  haveI : LocallyOfFiniteType (Spec.map (chartMap k w U)) := by
    rw [chartMap_spec k w hU]
    infer_instance
  haveI : LocallyOfFiniteType σ := by dsimp [σ, π, T]; infer_instance
  haveI : Algebra.FiniteType k S := chartFiniteType k σ hD
  let a₀ := Spec.preimage (hD.fromSpec ≫ π)
  let f₀ := G.appLE V D hDV
  have ha₀ : Spec.map a₀ = hD.fromSpec ≫ π := Spec.map_preimage _
  have hf₀ : Spec.map f₀ ≫ hV.fromSpec = hD.fromSpec ≫ G :=
    IsAffineOpen.SpecMap_appLE_fromSpec G hV hD hDV
  let a : A →ₐ[k] S := algebraMorphism k _ _ a₀ (by
    rw [ha₀, chartMap_spec k σ hD]; simp [σ])
  let f : B →ₐ[k] S := algebraMorphism k _ _ f₀ (by
    rw [chartMap_spec k x hV, ← Category.assoc, hf₀, Category.assoc, hov,
      chartMap_spec k σ hD])
  let F := FractionRing A
  let L := RatFunc F
  let eF := AffineSpace.SpecIso (ULift Unit) (CommRingCat.of F)
  let r : MvPolynomial (ULift Unit) F →+* L :=
    (algebraMap F[X] L).comp (MvPolynomial.uniqueAlgEquiv F (ULift Unit)).toRingHom
  let γF : Spec (CommRingCat.of L) ⟶ Line (Spec (CommRingCat.of F)) :=
    Spec.map (CommRingCat.ofHom r) ≫ eF.inv
  let uF : Spec (CommRingCat.of F) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A F))
  let γ : Spec (CommRingCat.of L) ⟶ T :=
    γF ≫ AffineSpace.map (ULift Unit) uF
  haveI : IsDominant γF := by
    have hr : Injective r := (IsFractionRing.injective F[X] L).comp
      (MvPolynomial.uniqueAlgEquiv F (ULift Unit)).injective
    haveI := spec_dominant_injective (CommRingCat.ofHom r) hr
    infer_instance
  haveI : IsDominant γ := by
    dsimp [γ, γF, uF]
    rw [AffineSpace.map_SpecMap, Category.assoc]
    rw [show eF = AffineSpace.SpecIso (ULift Unit) (CommRingCat.of F) from rfl]
    rw [Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc]
    haveI : IsDominant (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap A F)) ≫
        CommRingCat.ofHom r)) := spec_dominant_injective _
      ((IsFractionRing.injective F[X] L).comp (MvPolynomial.uniqueAlgEquiv F _).injective |>.comp
        (MvPolynomial.map_injective _ (IsFractionRing.injective A F)))
    infer_instance
  have hγ : Set.range γ ⊆ Set.range hD.fromSpec := by
    rintro _ ⟨z, rfl⟩
    rw [hD.range_fromSpec, show z = genericPoint (Spec (CommRingCat.of L)) from Subsingleton.elim _ _,
      generic_of_dominant]
    exact hηD
  let jl := IsOpenImmersion.lift hD.fromSpec γ hγ
  have hjl : jl ≫ hD.fromSpec = γ := IsOpenImmersion.lift_fac _ _ _
  have hγπ : γ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
    dsimp [γ, γF, π, uF]
    rw [Category.assoc, AffineSpace.map_over, Category.assoc, AffineSpace.SpecIso_inv_over_assoc,
      ← Spec.map_comp_assoc, ← Spec.map_comp]
    congr 1
    ext z
    change algebraMap F[X] L ((MvPolynomial.uniqueAlgEquiv F (ULift Unit))
      (MvPolynomial.C (algebraMap A F z))) = algebraMap A L z
    rw [show MvPolynomial.C (algebraMap A F z) =
        algebraMap F (MvPolynomial (ULift Unit) F) (algebraMap A F z) from rfl,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply F F[X] L,
      ← IsScalarTower.algebraMap_apply A F L]
  let l₀ := Spec.preimage jl
  have hl₀ : Spec.map l₀ = jl := Spec.map_preimage _
  let l : S →ₐ[k] L := ⟨l₀.hom, by
    intro c
    have he : Spec.map l₀ ≫ Spec.map (chartMap k σ D) =
        Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      rw [hl₀, chartMap_spec k σ hD, ← Category.assoc, hjl]
      dsimp [σ]
      rw [← Category.assoc, hγπ, ← Spec.map_comp]
      congr 1
    rw [← Spec.map_comp] at he
    exact congrArg (fun r : CommRingCat.of k ⟶ CommRingCat.of L ↦ r c)
      (Spec.map_injective he)⟩
  have ha : ∀ z, l (a z) = algebraMap A L z := by
    have hmaps : a₀ ≫ l₀ = CommRingCat.ofHom (algebraMap A L) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hl₀, ha₀, ← Category.assoc, hjl, hγπ]
    exact fun z ↦ congrArg (fun g : A ⟶ CommRingCat.of L ↦ g z) hmaps
  have hgeneric : Spec.map (f₀ ≫ l₀) ≫ hV.fromSpec = γ ≫ G := by
    rw [Spec.map_comp, Category.assoc, hf₀, ← Category.assoc, hl₀, hjl]
  have hf : Injective (l.comp f) := by
    haveI : IsDominant (Spec.map (f₀ ≫ l₀) ≫ hV.fromSpec) := hgeneric ▸ inferInstance
    haveI := IsDominant.of_comp_of_isOpenImmersion (Spec.map (f₀ ≫ l₀)) hV.fromSpec
    have hg := generic_of_dominant (Spec.map (f₀ ≫ l₀))
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine] at hg
    exact (RingHom.injective_iff_ker_eq_bot _).mpr (congrArg PrimeSpectrum.asIdeal hg)
  have hnt : ∃ b : B, ¬ ∃ c : F, l (f b) = RatFunc.C c := by
    by_contra! hn
    choose c hc using hn
    let bF : B →+* F :=
      { toFun := c
        map_one' := RatFunc.C_injective (by rw [← hc, map_one, map_one, map_one])
        map_mul' := fun a b ↦ RatFunc.C_injective (by rw [← hc, map_mul, map_mul, map_mul, hc, hc])
        map_zero' := RatFunc.C_injective (by rw [← hc, map_zero, map_zero, map_zero])
        map_add' := fun a b ↦ RatFunc.C_injective (by rw [← hc, map_add, map_add, map_add, hc, hc]) }
    let v : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of F) :=
      Spec.map (CommRingCat.ofHom (RatFunc.C : F →+* L))
    let g : Spec (CommRingCat.of F) ⟶ X := Spec.map (CommRingCat.ofHom bF) ≫ hV.fromSpec
    let TF := Line (Spec (CommRingCat.of F))
    let πF : TF ⟶ Spec (CommRingCat.of F) := TF ↘ Spec (CommRingCat.of F)
    let HF : TF ⟶ X := AffineSpace.map (ULift Unit) uF ≫ G
    have hγF : γF ≫ πF = v := by
      dsimp [γF, πF, v]
      rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
      congr 1
      ext z
      change algebraMap F[X] L ((MvPolynomial.uniqueAlgEquiv F (ULift Unit))
        (algebraMap F (MvPolynomial (ULift Unit) F) z)) = RatFunc.C z
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply F F[X] L, RatFunc.algebraMap_eq_C]
    have hgeneric' : γF ≫ HF = v ≫ g := by
      change γF ≫ _ ≫ G = v ≫ g
      rw [← Category.assoc]
      change γ ≫ G = _
      rw [← hgeneric]
      dsimp [v, g]
      rw [← Spec.map_comp_assoc]
      congr 2
      ext z
      exact hc z
    have hHFover : HF ≫ x = πF ≫ uF ≫ Spec.map (chartMap k w U) := by
      change (AffineSpace.map (ULift Unit) uF ≫ G) ≫ x = _
      rw [Category.assoc, hov]
      change AffineSpace.map (ULift Unit) uF ≫ (T ↘ Spec A) ≫ _ = _
      rw [AffineSpace.map_over_assoc]
    have hgOver : g ≫ x = uF ≫ Spec.map (chartMap k w U) := by
      have hvEq : v ≫ (g ≫ x) = v ≫ (uF ≫ Spec.map (chartMap k w U)) := by
        rw [← Category.assoc, ← hgeneric', Category.assoc, hHFover, ← Category.assoc, hγF]
      let r₁ := Spec.preimage (g ≫ x)
      let r₂ := Spec.preimage (uF ≫ Spec.map (chartMap k w U))
      have hh : Spec.map r₁ = Spec.map r₂ := by
        congr 1
        ext y
        apply RatFunc.C_injective (K := F)
        have eqComp : r₁ ≫ CommRingCat.ofHom RatFunc.C =
            r₂ ≫ CommRingCat.ofHom RatFunc.C := by
          simpa only [v, r₁, r₂, Spec.preimage_comp, Spec.preimage_map] using
            congrArg Spec.preimage hvEq
        exact congrArg (fun r : CommRingCat.of k ⟶ CommRingCat.of L ↦ r y) eqComp
      simpa [r₁, r₂] using hh
    have hHF : HF = πF ≫ g :=
      ext_of_isDominant_of_isSeparated x (by rw [hHFover, Category.assoc, hgOver]) γF (by
        calc
          γF ≫ HF = v ≫ g := hgeneric'
          _ = (γF ≫ πF) ≫ g := by rw [hγF]
          _ = γF ≫ (πF ≫ g) := Category.assoc _ _ _)
    let incl := uF ≫ hU.fromSpec
    haveI : IsDominant uF := spec_dominant_injective _ (IsFractionRing.injective A F)
    haveI : IsDominant hU.fromSpec :=
      ⟨hU.fromSpec.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    haveI : IsDominant incl := by dsimp [incl]; infer_instance
    apply hEndpoints
    have hsOver (c : Γ(W, ⊤)) : (constantSection W c ≫ H) ≫ x = w := by
      simp only [Category.assoc, hOver, constantSection, AffineSpace.homOfVector_over_assoc,
        Category.id_comp]
    refine ext_of_isDominant_of_isSeparated x ((hsOver 0).trans (hsOver 1).symm) incl ?_
    have hs (m : ℕ) : incl ≫ constantSection W (m : Γ(W, ⊤)) ≫ H = g := by
      rw [← Category.assoc, ← section_naturality, Category.assoc]
      have he : AffineSpace.map (ULift Unit) incl ≫ H = HF := by
        simp [incl, AffineSpace.map_comp, HF, G, Uline, Category.assoc]
      rw [he, hHF, ← Category.assoc]
      simp only [constantSection, πF, TF, AffineSpace.homOfVector_over, Category.id_comp]
    simpa using (hs 0).trans (hs 1).symm
  have hd : ringKrullDim B < ringKrullDim A + 1 := by
    rw [← chartDim k x hV, ← chartDim k w hU]
    exact hDim
  obtain ⟨q, P, hq, hP, hp, hPd⟩ := find_prime_slice k A B S a f l ha hf hnt hd
  letI : P.IsPrime := hp
  let j₀ : Spec (CommRingCat.of (A ⧸ P)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))
  haveI : IsClosedImmersion j₀ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let j := j₀ ≫ hU.fromSpec
  haveI : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated w
  apply image_from_affine k w H (CommRingCat.of (A ⧸ P)) j
  · rw [chartDim k w hU]
    exact hPd
  · have hbase : π (hD.fromSpec q) ∈ Set.range j₀ := by
      change (hD.fromSpec ≫ π) q ∈ Set.range j₀
      rw [← ha₀]
      change PrimeSpectrum.comap a₀.hom q ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P))
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        PrimeSpectrum.mem_zeroLocus, Ideal.mk_ker]
      exact hP
    let pb := AffineSpace.isPullback_map (n := ULift Unit) j₀
    have hmem : hD.fromSpec q ∈ Set.range (AffineSpace.map (ULift Unit) j₀) := by
      rw [range_eq_range_of_surjective _ _ pb.isoPullback.hom pb.isoPullback_hom_fst,
        Scheme.Pullback.range_fst]
      exact hbase
    obtain ⟨z, hz⟩ := hmem
    apply dominant_of_generic
    refine ⟨z, ?_⟩
    have hxgen : hV.fromSpec (⊥ : PrimeSpectrum B) = genericPoint X := by
      rw [← genericPoint_eq_bot_of_affine]
      exact genericPoint_eq_of_isOpenImmersion hV.fromSpec
    rw [← hxgen]
    have hvq : G (hD.fromSpec q) = hV.fromSpec (⊥ : PrimeSpectrum B) := by
      calc
        G (hD.fromSpec q) = (hD.fromSpec ≫ G) q := rfl
        _ = (Spec.map f₀ ≫ hV.fromSpec) q := congrArg (fun g : Spec S ⟶ X ↦ g q) hf₀.symm
        _ = _ := congrArg (fun p : PrimeSpectrum B ↦ hV.fromSpec p) hq
    change (AffineSpace.map (ULift Unit) (j₀ ≫ hU.fromSpec) ≫ H) z = _
    rw [AffineSpace.map_comp, Category.assoc]
    change G (AffineSpace.map (ULift Unit) j₀ z) = _
    rw [hz, hvq]
