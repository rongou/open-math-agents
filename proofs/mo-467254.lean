import OMAStatements.S_mo_467254

/- Crux: counterL_pushforward. For every field k, let X be the affine quadric cone
uv = w² and let f : Y → X be the modification from the Rees algebra of
(u⁴,u²w,wv,v²) defined below. Write L(p) = min(ord_p(f* u), ord_p(f* w))
for each prime divisor p of Y. For every open U of X and every nonzero
a in the function field of X, the following conditions are equivalent:
  (∀ prime divisors p of Y with f(p) ∈ U, L(p) ≤ ord_p(f* a))
  (∀ prime divisors q of X in U, pushCoefficient f L q ≤ ord_q(a)).
Here pushCoefficient f L q sums [κ(p) : κ(q)] L(p) over the prime divisors
p in the support of L with f(p) = q. -/



open AlgebraicGeometry CategoryTheory
open AddMonoidAlgebra
open HomogeneousLocalization
open scoped nonZeroDivisors

universe u

namespace Counter

noncomputable section

private def exponent (i : Fin 7) : ℕ × (ℤ × ℤ) :=
  ![(0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 4, 0), (1, 3, 1), (1, 2, 3), (1, 2, 4)] i

private def semigroup : AddSubmonoid (ℕ × (ℤ × ℤ)) := AddSubmonoid.closure (Set.range exponent)

private def generator (i : Fin 7) : semigroup :=
  ⟨exponent i, AddSubmonoid.subset_closure (Set.mem_range_self i)⟩

private def degree : semigroup →+ ℕ :=
  (AddMonoidHom.fst ℕ (ℤ × ℤ)).comp semigroup.subtype

private def chartGenerator (i : Fin 4) : Fin 7 := ⟨i + 3, by omega⟩

private def chartLinear (i : Fin 4) (r : ℤ × ℤ) : ℤ × ℤ :=
  ![(r.1 + r.2, r.2), (2 * r.1 + r.2, r.1 + r.2),
    (r.1, 2 * r.1 + r.2), (2 * r.1 - r.2, r.1)] i

private theorem chartLinear_add (i : Fin 4) (r s : ℤ × ℤ) :
    chartLinear i (r + s) = chartLinear i r + chartLinear i s := by
  fin_cases i <;> apply Prod.ext <;> simp [chartLinear, Prod.fst_add, Prod.snd_add] <;> ring

private theorem chartLinear_injective (i : Fin 4) : Function.Injective (chartLinear i) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases i <;> simp [chartLinear] at h₁ h₂ <;> exact Prod.ext (by omega) (by omega)

private def chartExponent (i : Fin 4) : (ℕ × (ℤ × ℤ)) →+ (ℤ × ℤ) where
  toFun r := chartLinear i (r.2 - r.1 • (exponent (chartGenerator i)).2)
  map_zero' := by fin_cases i <;> rfl
  map_add' r s := by
    simp only [Prod.fst_add, Prod.snd_add, add_nsmul, add_sub_add_comm, chartLinear_add]

private theorem chartExponent_nonneg (i : Fin 4) (r : semigroup) :
    0 ≤ (chartExponent i r).1 ∧ 0 ≤ (chartExponent i r).2 := by
  obtain ⟨r, hr⟩ := r
  refine AddSubmonoid.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) hr
  · obtain ⟨j, rfl⟩ := hx
    fin_cases i <;> fin_cases j <;> decide
  · simp
  · simpa only [map_add, Prod.fst_add, Prod.snd_add] using
      And.intro (add_nonneg hx.1 hy.1) (add_nonneg hx.2 hy.2)

private def chartNat (i : Fin 4) : semigroup →+ (ℕ × ℕ) where
  toFun r := ((chartExponent i r).1.toNat, (chartExponent i r).2.toNat)
  map_zero' := by
    change ((chartExponent i 0).1.toNat, (chartExponent i 0).2.toNat) = 0
    rw [map_zero]
    rfl
  map_add' r s := by
    have hr := chartExponent_nonneg i r
    have hs := chartExponent_nonneg i s
    change ((chartExponent i (r.1 + s.1)).1.toNat, (chartExponent i (r.1 + s.1)).2.toNat) = _
    rw [map_add]
    exact Prod.ext (Int.toNat_add hr.1 hs.1) (Int.toNat_add hr.2 hs.2)

private theorem chartNat_inj_same_degree (i : Fin 4) {r s : semigroup}
    (hdegree : degree r = degree s) (hchart : chartNat i r = chartNat i s) : r = s := by
  have hr := chartExponent_nonneg i r
  have hs := chartExponent_nonneg i s
  have h₁ := congrArg (fun p : ℕ × ℕ => (p.1 : ℤ)) hchart
  have h₂ := congrArg (fun p : ℕ × ℕ => (p.2 : ℤ)) hchart
  change ((chartExponent i r).1.toNat : ℤ) = ((chartExponent i s).1.toNat : ℤ) at h₁
  change ((chartExponent i r).2.toNat : ℤ) = ((chartExponent i s).2.toNat : ℤ) at h₂
  rw [Int.toNat_of_nonneg hr.1, Int.toNat_of_nonneg hs.1] at h₁
  rw [Int.toNat_of_nonneg hr.2, Int.toNat_of_nonneg hs.2] at h₂
  have he := chartLinear_injective i (Prod.ext h₁ h₂)
  change r.1.1 = s.1.1 at hdegree
  change r.1.2 - r.1.1 • (exponent (chartGenerator i)).2 =
    s.1.2 - s.1.1 • (exponent (chartGenerator i)).2 at he
  rw [hdegree, sub_left_inj] at he
  exact Subtype.ext (Prod.ext hdegree he)

private abbrev grade (k : Type u) [Field k] :=
  AddMonoidAlgebra.gradeBy k degree

private def monomial (k : Type u) [Field k] (j : Fin 7) : AddMonoidAlgebra k semigroup :=
  AddMonoidAlgebra.single (generator j) 1

private def hgen (k : Type u) [Field k] (i : Fin 4) := monomial k (chartGenerator i)

private theorem genGrade (k : Type u) [Field k] (i : Fin 4) : hgen k i ∈ grade k 1 := by
  have hi : degree (generator (chartGenerator i)) = 1 := by fin_cases i <;> rfl
  rw [← hi]
  exact AddMonoidAlgebra.single_mem_gradeBy _ _ _

private def chartBase (k : Type u) [Field k] (i : Fin 4) :=
  AddMonoidAlgebra.mapDomainRingHom k (chartNat i)

private theorem chartBase_monomial (k : Type u) [Field k] (i : Fin 4) (j : Fin 7) :
    chartBase k i (monomial k j) = AddMonoidAlgebra.single (chartNat i (generator j)) 1 := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]

private theorem chartBase_gen (k : Type u) [Field k] (i : Fin 4) :
    chartBase k i (hgen k i) = 1 := by
  rw [hgen, chartBase_monomial, AddMonoidAlgebra.one_def]
  congr 1
  fin_cases i <;> decide

private def chartRingHom (k : Type u) [Field k] (i : Fin 4) :
    HomogeneousLocalization.Away (grade k) (hgen k i) →+* AddMonoidAlgebra k (ℕ × ℕ) :=
  (Localization.awayLift (chartBase k i) (hgen k i) (by rw [chartBase_gen]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (hgen k i)))

private theorem chartRingHom_mk (k : Type u) [Field k] (i : Fin 4) (n : ℕ)
    (a : AddMonoidAlgebra k semigroup) (ha : a ∈ grade k (n • (1 : ℕ))) :
    chartRingHom k i (HomogeneousLocalization.Away.mk (grade k) (genGrade k i) n a ha) =
      chartBase k i a := by
  simp only [chartRingHom, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
  rw [Localization.awayLift_mk _ _ a 1 (by rw [chartBase_gen, mul_one]), one_pow, mul_one]

private theorem chartRingHom_injective (k : Type u) [Field k] (i : Fin 4) :
    Function.Injective (chartRingHom k i) := by
  apply (injective_iff_map_eq_zero (chartRingHom k i)).2
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grade k) (genGrade k i) z
  rw [chartRingHom_mk] at hz
  have hinj : Set.InjOn (chartNat i) {r | degree r = n • (1 : ℕ)} :=
    fun _ hr _ hs h => chartNat_inj_same_degree i (hr.trans hs.symm) h
  have hz' : Finsupp.mapDomain (chartNat i) a.coeff = Finsupp.mapDomain (chartNat i) 0 := by
    rw [Finsupp.mapDomain_zero, ← AddMonoidAlgebra.coeff_mapDomain]
    exact congrArg AddMonoidAlgebra.coeff hz
  have ha0 : a.coeff = 0 :=
    Finsupp.mapDomain_injOn _ hinj ha (by simp) hz'
  have ha1 : a = 0 := AddMonoidAlgebra.coeff_injective ha0
  subst a
  exact HomogeneousLocalization.mk_eq_zero_of_num _ rfl

private def chartFraction (k : Type u) [Field k] (i : Fin 4) (j : Fin 7) :
    HomogeneousLocalization.Away (grade k) (hgen k i) :=
  HomogeneousLocalization.Away.mk (grade k) (genGrade k i) (degree (generator j))
    (monomial k j) (by rw [nsmul_eq_mul, mul_one]; exact AddMonoidAlgebra.single_mem_gradeBy _ _ _)

private theorem chartRingHom_fraction (k : Type u) [Field k] (i : Fin 4) (j : Fin 7) :
    chartRingHom k i (chartFraction k i j) =
      AddMonoidAlgebra.single (chartNat i (generator j)) 1 := by
  rw [chartFraction, chartRingHom_mk, chartBase_monomial]

private theorem chartRingHom_surjective (k : Type u) [Field k] (i : Fin 4) :
    Function.Surjective (chartRingHom k i) := by
  have hx : chartNat i (generator (![0, 3, 4, 5] i)) = (1, 0) := by fin_cases i <;> decide
  have hy : chartNat i (generator (![4, 5, 6, 2] i)) = (0, 1) := by fin_cases i <;> decide
  let f := chartRingHom k i
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero f⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add f p q⟩
  | single m c =>
    let a : AddMonoidAlgebra k semigroup := AddMonoidAlgebra.single 0 c
    have ha : a ∈ grade k (0 • (1 : ℕ)) := AddMonoidAlgebra.single_mem_gradeBy _ _ _
    let z := HomogeneousLocalization.Away.mk (grade k) (genGrade k i) 0 a ha
    refine ⟨chartFraction k i (![0, 3, 4, 5] i) ^ m.1 *
      chartFraction k i (![4, 5, 6, 2] i) ^ m.2 * z, ?_⟩
    simp only [f, z, a, map_mul, map_pow, chartRingHom_fraction, chartRingHom_mk,
      hx, hy, chartBase, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, one_mul, add_zero]
    congr 1 <;> simp [nsmul_eq_mul]

private def chartRingEquiv (k : Type u) [Field k] (i : Fin 4) :
    HomogeneousLocalization.Away (grade k) (hgen k i) ≃+* AddMonoidAlgebra k (ℕ × ℕ) :=
  RingEquiv.ofBijective (chartRingHom k i)
    ⟨chartRingHom_injective k i, chartRingHom_surjective k i⟩

private theorem adjoinMonomials {k : Type u} [Field k] {R : Type u} [CommSemiring R]
    [Algebra R (AddMonoidAlgebra k semigroup)]
    (S : Subalgebra R (AddMonoidAlgebra k semigroup))
    (hS : ∀ j, monomial k j ∈ S)
    (hconst : ∀ c : k, AddMonoidAlgebra.single (0 : semigroup) c ∈ S) : S = ⊤ := by
  have hmono : ∀ a : semigroup, AddMonoidAlgebra.single a (1 : k) ∈ S := by
    rintro ⟨a, ha⟩
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hS j
    | zero =>
      change AddMonoidAlgebra.single (0 : semigroup) (1 : k) ∈ S
      rw [← AddMonoidAlgebra.one_def]
      exact S.one_mem
    | add x y hx hy ihx ihy =>
      change AddMonoidAlgebra.single ((⟨x, hx⟩ : semigroup) + ⟨y, hy⟩) (1 : k) ∈ S
      simpa only [AddMonoidAlgebra.single_mul_single, mul_one] using S.mul_mem ihx ihy
  apply top_unique
  intro a ha
  clear ha
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | single a c =>
    simpa only [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      using S.mul_mem (hconst c) (hmono a)

private instance totalFiniteType (k : Type u) [Field k] :
    Algebra.FiniteType k (AddMonoidAlgebra k semigroup) := by
  classical
  refine ⟨⟨Finset.univ.image (monomial k), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact adjoinMonomials _ (fun j => Algebra.subset_adjoin (Set.mem_range_self j))
    (fun c => Subalgebra.algebraMap_mem _ c)

private theorem adjoinPositive (k : Type u) [Field k] :
    Algebra.adjoin (grade k 0) (Set.range (hgen k)) = ⊤ := by
  apply adjoinMonomials
  swap
  · intro c
    exact Subalgebra.algebraMap_mem _ (⟨AddMonoidAlgebra.single 0 c,
      AddMonoidAlgebra.single_mem_gradeBy _ _ _⟩ : grade k 0)
  intro j
  by_cases hj : 3 ≤ j.val
  · have hi : chartGenerator ⟨j.val - 3, by omega⟩ = j := by apply Fin.ext; simp [chartGenerator]; omega
    exact Algebra.subset_adjoin ⟨⟨j.val - 3, by omega⟩, congrArg (monomial k) hi⟩
  · have hj0 : degree (generator j) = 0 := by
      have hj' : j.val < 3 := Nat.lt_of_not_ge hj
      fin_cases j <;> first | rfl | exact (False.elim ((by decide : ¬ _) hj'))
    have hd : monomial k j ∈ grade k 0 := by
      rw [← hj0]
      exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
    exact (Algebra.adjoin (grade k 0) (Set.range (hgen k))).algebraMap_mem ⟨monomial k j, hd⟩

private abbrev X (k : Type u) [Field k] := Spec (CommRingCat.of (grade k 0))
private abbrev Y (k : Type u) [Field k] := Proj (grade k)
private def f (k : Type u) [Field k] : Y k ⟶ X k := Proj.toSpecZero (grade k)

private instance fProper (k : Type u) [Field k] : IsProper (f k) := by
  classical
  letI : Algebra.FiniteType (grade k 0) (AddMonoidAlgebra k semigroup) :=
    ⟨⟨Finset.univ.image (hgen k), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact adjoinPositive k⟩⟩
  unfold f
  infer_instance

private def chartCover (k : Type u) [Field k] : (Y k).AffineOpenCover where
  I₀ := Fin 4
  X i := CommRingCat.of (HomogeneousLocalization.Away (grade k) (hgen k i))
  f i := Proj.awayι (grade k) (hgen k i) (genGrade k i) (by decide)
  idx y :=
    (TopologicalSpace.Opens.mem_iSup.mp ((Proj.iSup_basicOpen_eq_top' (grade k) (hgen k)
      (fun i => ⟨1, genGrade k i⟩) (adjoinPositive k)).ge (Set.mem_univ y))).choose
  covers y := by
    change y ∈ (Proj.awayι (grade k) (hgen k _) (genGrade k _) _).opensRange
    rw [Proj.opensRange_awayι]
    exact (TopologicalSpace.Opens.mem_iSup.mp
      ((Proj.iSup_basicOpen_eq_top' (grade k) (hgen k) (fun i => ⟨1, genGrade k i⟩)
        (adjoinPositive k)).ge (Set.mem_univ y))).choose_spec

private def baseProjection (k : Type u) [Field k] :
    AddMonoidAlgebra k semigroup →+* grade k 0 := GradedRing.projZeroRingHom' (grade k)

private def baseConstants (k : Type u) [Field k] : k →+* grade k 0 :=
  (baseProjection k).comp (algebraMap k (AddMonoidAlgebra k semigroup))

private instance baseAlgebra (k : Type u) [Field k] : Algebra k (grade k 0) :=
  (baseConstants k).toAlgebra

private def projectionAlgHom (k : Type u) [Field k] :
    AddMonoidAlgebra k semigroup →ₐ[k] grade k 0 where
  __ := baseProjection k
  commutes' _ := rfl

private instance baseFiniteType (k : Type u) [Field k] : Algebra.FiniteType k (grade k 0) :=
  Algebra.FiniteType.of_surjective (projectionAlgHom k) (GradedRing.projZeroRingHom'_surjective _)

private def sX (k : Type u) [Field k] : X k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (baseConstants k))

private instance sXFinite (k : Type u) [Field k] : LocallyOfFiniteType (sX k) := by
  unfold sX
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (show (algebraMap k (grade k 0)).FiniteType from inferInstanceAs (Algebra.FiniteType k (grade k 0)))

private instance sXCompact (k : Type u) [Field k] : QuasiCompact (sX k) := by
  unfold sX
  infer_instance

private instance sXSeparated (k : Type u) [Field k] : IsSeparated (sX k) := by
  unfold sX
  infer_instance

private instance semigroupUniqueSums : UniqueSums semigroup :=
  UniqueSums.of_injective_addHom (f := (semigroup.subtype : semigroup →+ (ℕ × (ℤ × ℤ))).toAddHom)
    (fun _ _ h => Subtype.ext h) inferInstance

private instance totalDomain (k : Type u) [Field k] : IsDomain (AddMonoidAlgebra k semigroup) :=
  NoZeroDivisors.to_isDomain _

private instance baseDomain (k : Type u) [Field k] : IsDomain (grade k 0) :=
  Function.Injective.isDomain (algebraMap (grade k 0) (AddMonoidAlgebra k semigroup)) Subtype.val_injective

private instance xIntegral (k : Type u) [Field k] : IsIntegral (X k) := inferInstance

private def projZeroPoint (k : Type u) [Field k] : ProjectiveSpectrum (grade k) where
  asHomogeneousIdeal := ⊥
  isPrime := by simpa using (Ideal.bot_prime : (⊥ : Ideal (AddMonoidAlgebra k semigroup)).IsPrime)
  not_irrelevant_le h := by
    have hg : hgen k 0 ∈ HomogeneousIdeal.irrelevant (grade k) :=
      HomogeneousIdeal.mem_irrelevant_of_mem (grade k) (by decide) (genGrade k 0)
    have hz : hgen k 0 = 0 := by
      have hz := h hg
      change hgen k 0 ∈ (⊥ : Ideal (AddMonoidAlgebra k semigroup)) at hz
      exact hz
    exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero hz

private instance yIrreducible (k : Type u) [Field k] : IrreducibleSpace (Y k) := by
  let z := projZeroPoint k
  have hz : IsGenericPoint z (Set.univ : Set (ProjectiveSpectrum (grade k))) := by
    change closure {z} = _
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    rw [ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.zeroLocus_bot _
  exact (irreducibleSpace_def _).mpr hz.isIrreducible

private def polynomialExponents : (ℕ × ℕ) ≃+ (Fin 2 →₀ ℕ) where
  toFun p := Finsupp.equivFunOnFinite.symm ![p.1, p.2]
  invFun d := (d 0, d 1)
  left_inv p := by simp
  right_inv d := by ext j; fin_cases j <;> simp
  map_add' p q := by ext j; fin_cases j <;> simp

private def polynomialEquiv (k : Type u) [Field k] :
    AddMonoidAlgebra k (ℕ × ℕ) ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AddMonoidAlgebra.domCongr k k polynomialExponents

private instance yIntegral (k : Type u) [Field k] : IsIntegral (Y k) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  refine ⟨inferInstance, (IsReduced.iff_of_openCover (Y k) (chartCover k).openCover).mpr ?_⟩
  intro i
  apply (affine_isReduced_iff _).mpr
  change _root_.IsReduced (HomogeneousLocalization.Away (grade k) (hgen k i))
  let e := (chartRingEquiv k i).trans (polynomialEquiv k).toRingEquiv
  letI : IsDomain (HomogeneousLocalization.Away (grade k) (hgen k i)) :=
    Function.Injective.isDomain e.toRingHom e.injective
  infer_instance

private theorem chartRingHom_fromZero (k : Type u) [Field k] (i : Fin 4) (a : grade k 0) :
    chartRingHom k i (HomogeneousLocalization.fromZeroRingHom (grade k) _ a) =
      chartBase k i a.val := by
  exact chartRingHom_mk k i 0 a.val a.property

private theorem fSmooth (k : Type u) [Field k] : Smooth (f k ≫ sX k) := by
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u}) (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) (chartCover k).openCover]
  intro i
  change Fin 4 at i
  change Smooth (Proj.awayι (grade k) (hgen k i) (genGrade k i) _ ≫ (f k ≫ sX k))
  rw [← Category.assoc, f, Proj.awayι_toSpecZero, sX, ← Spec.map_comp]
  rw [HasRingHomProperty.Spec_iff (P := @Smooth) (Q := RingHom.Smooth)]
  let g := (HomogeneousLocalization.fromZeroRingHom (grade k) (Submonoid.powers (hgen k i))).comp
    (baseConstants k)
  change g.Smooth
  letI := g.toAlgebra
  let e : HomogeneousLocalization.Away (grade k) (hgen k i) ≃ₐ[k] AddMonoidAlgebra k (ℕ × ℕ) :=
    { chartRingEquiv k i with
      commutes' := fun c => by
        change chartRingHom k i (HomogeneousLocalization.fromZeroRingHom (grade k) _
          (baseConstants k c)) = _
        rw [chartRingHom_fromZero]
        have h : ((baseConstants k c : grade k 0) : AddMonoidAlgebra k semigroup) =
            AddMonoidAlgebra.single 0 c := by
          exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (grade k)
            (⟨AddMonoidAlgebra.single 0 c, AddMonoidAlgebra.single_mem_gradeBy _ _ _⟩ : grade k 0))
        rw [h]
        change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
        rw [AddMonoidAlgebra.mapDomain_single, map_zero]
        rfl }
  rw [show g = algebraMap k _ from rfl, RingHom.smooth_algebraMap]
  letI : Algebra.Smooth k (MvPolynomial (Fin 2) k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv ((e.trans (polynomialEquiv k)).symm)

private theorem integrallyClosed_gradeZero {ι A σ : Type*} [AddCommMonoid ι] [DecidableEq ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ι → σ) [GradedRing G] :
    IsIntegrallyClosed (G 0) := by
  let R := G 0
  let inc : R →+* A := algebraMap (G 0) A
  have hinc : Function.Injective inc := Subtype.val_injective
  letI : IsDomain R := Function.Injective.isDomain inc hinc
  let K := FractionRing R
  let M := FractionRing A
  let j : R →+* M := (algebraMap A M).comp inc
  have hj : Function.Injective j := (IsFractionRing.injective A M).comp hinc
  let g : K →+* M := IsFractionRing.lift hj
  have hg (r : R) : g (algebraMap R K r) = algebraMap A M (inc r) :=
    IsFractionRing.lift_algebraMap hj r
  refine (isIntegrallyClosed_iff (K := K)).mpr ?_
  intro z hz
  have hi : IsIntegral A (g z) :=
    IsIntegral.map_of_comp_eq inc g (RingHom.ext fun r => (hg r).symm) hz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective R z
  have hb' : algebraMap R K b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hprod : z * algebraMap R K b = algebraMap R K a := by
    rw [← hfrac, div_mul_cancel₀ _ hb']
  have heq : y * inc b = inc a := by
    apply IsFractionRing.injective A M
    rw [map_mul, hy, ← hg, ← map_mul, hprod, hg]
  change y * (b : A) = (a : A) at heq
  let y₀ : R := DirectSum.decompose G y 0
  have heq₀ : y₀ * b = a := by
    apply hinc
    change ((DirectSum.decompose G y 0 : G 0) : A) * (b : A) = (a : A)
    rw [← DirectSum.coe_decompose_mul_of_right_mem_zero G b.property, heq]
    exact DirectSum.decompose_of_mem_same G a.property
  refine ⟨y₀, mul_right_cancel₀ hb' ?_⟩
  rw [← map_mul, heq₀, hprod]


private def planeExponent : (ℕ × (ℤ × ℤ)) →+ (ℤ × ℤ) where
  toFun r := (2 * r.2.1 - r.2.2, r.2.2)
  map_zero' := rfl
  map_add' r s := by
    apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> ring

private theorem planeExponent_nonneg (r : semigroup) :
    0 ≤ (planeExponent r).1 ∧ 0 ≤ (planeExponent r).2 := by
  obtain ⟨r, hr⟩ := r
  refine AddSubmonoid.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) hr
  · obtain ⟨j, rfl⟩ := hx
    fin_cases j <;> decide
  · simp
  · simpa only [map_add, Prod.fst_add, Prod.snd_add] using
      And.intro (add_nonneg hx.1 hy.1) (add_nonneg hx.2 hy.2)

private def planeNat : semigroup →+ (ℕ × ℕ) where
  toFun r := ((planeExponent r).1.toNat, (planeExponent r).2.toNat)
  map_zero' := rfl
  map_add' r s := by
    have hr := planeExponent_nonneg r
    have hs := planeExponent_nonneg s
    change ((planeExponent (r.1 + s.1)).1.toNat, (planeExponent (r.1 + s.1)).2.toNat) = _
    rw [map_add]
    exact Prod.ext (Int.toNat_add hr.1 hs.1) (Int.toNat_add hr.2 hs.2)

private theorem planeNat_inj_same_degree {r s : semigroup}
    (hdegree : degree r = degree s) (hplane : planeNat r = planeNat s) : r = s := by
  have hr := planeExponent_nonneg r
  have hs := planeExponent_nonneg s
  have h₁ := congrArg (fun p : ℕ × ℕ => (p.1 : ℤ)) hplane
  have h₂ := congrArg (fun p : ℕ × ℕ => (p.2 : ℤ)) hplane
  change ((planeExponent r).1.toNat : ℤ) = ((planeExponent s).1.toNat : ℤ) at h₁
  change ((planeExponent r).2.toNat : ℤ) = ((planeExponent s).2.toNat : ℤ) at h₂
  rw [Int.toNat_of_nonneg hr.1, Int.toNat_of_nonneg hs.1] at h₁
  rw [Int.toNat_of_nonneg hr.2, Int.toNat_of_nonneg hs.2] at h₂
  change 2 * r.1.2.1 - r.1.2.2 = 2 * s.1.2.1 - s.1.2.2 at h₁
  change r.1.2.2 = s.1.2.2 at h₂
  exact Subtype.ext (Prod.ext hdegree (Prod.ext (by omega) h₂))

private def parity : (ℕ × ℕ) →+ ZMod 2 :=
  ((Nat.castAddMonoidHom (ZMod 2)).comp (AddMonoidHom.fst ℕ ℕ)) +
    ((Nat.castAddMonoidHom (ZMod 2)).comp (AddMonoidHom.snd ℕ ℕ))

private theorem planeNat_even (r : semigroup) : parity (planeNat r) = 0 := by
  obtain ⟨r, hr⟩ := r
  induction hr using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    change parity (planeNat (generator j)) = 0
    fin_cases j <;> decide
  | zero =>
    change parity (planeNat 0) = 0
    simp
  | add x y hx hy ihx ihy =>
    change parity (planeNat ((⟨x, hx⟩ : semigroup) + ⟨y, hy⟩)) = 0
    rw [map_add, map_add, ihx, ihy, add_zero]

private theorem planeNat_surj_even (m : ℕ × ℕ) (hm : parity m = 0) :
    ∃ r : semigroup, degree r = 0 ∧ planeNat r = m := by
  obtain ⟨a, b⟩ := m
  change (a : ZMod 2) + (b : ZMod 2) = 0 at hm
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hm
  let r := (a / 2) • generator 0 + (a % 2) • generator 1 + (b / 2) • generator 2
  refine ⟨r, ?_, ?_⟩
  · unfold r
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul]
    change (a / 2) • (0 : ℕ) + (a % 2) • (0 : ℕ) + (b / 2) • (0 : ℕ) = 0
    simp
  · unfold r
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul]
    change (a / 2) • ((2, 0) : ℕ × ℕ) + (a % 2) • ((1, 1) : ℕ × ℕ) +
      (b / 2) • ((0, 2) : ℕ × ℕ) = (a, b)
    apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add, nsmul_eq_mul] <;> omega

private abbrev evenGrade (k : Type u) [Field k] := AddMonoidAlgebra.gradeBy k parity

private def planeMap (k : Type u) [Field k] :=
  AddMonoidAlgebra.mapDomainRingHom k planeNat

private def evenRingHom (k : Type u) [Field k] : grade k 0 →+* evenGrade k 0 where
  toFun a := ⟨planeMap k a.val, by
    classical
    intro m hm
    change m ∈ (planeMap k a.val).coeff.support at hm
    rw [show (planeMap k a.val).coeff = Finsupp.mapDomain planeNat a.val.coeff from
      AddMonoidAlgebra.coeff_mapDomain _ _] at hm
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    exact planeNat_even r⟩
  map_one' := Subtype.ext (map_one (planeMap k))
  map_zero' := Subtype.ext (map_zero (planeMap k))
  map_add' a b := Subtype.ext (map_add (planeMap k) a.val b.val)
  map_mul' a b := Subtype.ext (map_mul (planeMap k) a.val b.val)

private theorem evenRingHom_injective (k : Type u) [Field k] :
    Function.Injective (evenRingHom k) := by
  intro a b h
  have hinj : Set.InjOn planeNat {r | degree r = 0} :=
    fun _ hr _ hs h => planeNat_inj_same_degree (hr.trans hs.symm) h
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injOn _ hinj a.property b.property
  have hh := congrArg (fun w : evenGrade k 0 => w.val.coeff) h
  change (AddMonoidAlgebra.mapDomain planeNat a.val).coeff =
    (AddMonoidAlgebra.mapDomain planeNat b.val).coeff at hh
  simpa only [AddMonoidAlgebra.coeff_mapDomain] using hh

private theorem evenRingHom_surjective (k : Type u) [Field k] :
    Function.Surjective (evenRingHom k) := by
  have aux (z : AddMonoidAlgebra k (ℕ × ℕ)) :
      ∃ a : grade k 0, evenRingHom k a = DirectSum.decompose (evenGrade k) z 0 := by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, DirectSum.decompose_add, DirectSum.add_apply]⟩
    | single m c =>
      by_cases hm : parity m = 0
      · obtain ⟨r, hr, hmap⟩ := planeNat_surj_even m hm
        have hx : AddMonoidAlgebra.single r c ∈ grade k 0 := by
          rw [← hr]
          exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
        have hm' : AddMonoidAlgebra.single m c ∈ evenGrade k 0 := by
          rw [← hm]
          exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
        refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
        rw [DirectSum.decompose_of_mem_same _ hm']
        change AddMonoidAlgebra.mapDomain planeNat (AddMonoidAlgebra.single r c) = _
        rw [AddMonoidAlgebra.mapDomain_single, hmap]
      · refine ⟨0, Subtype.ext ?_⟩
        rw [map_zero, DirectSum.decompose_of_mem_ne (evenGrade k)
          (AddMonoidAlgebra.single_mem_gradeBy parity m c) hm]
        rfl
  intro b
  obtain ⟨a, ha⟩ := aux b.val
  exact ⟨a, ha.trans (Subtype.ext (DirectSum.decompose_of_mem_same _ b.property))⟩

private theorem baseIntegrallyClosed (k : Type u) [Field k] :
    IsIntegrallyClosed (grade k 0) := by
  letI : IsDomain (AddMonoidAlgebra k (ℕ × ℕ)) :=
    Function.Injective.isDomain (polynomialEquiv k).toRingHom (polynomialEquiv k).injective
  letI : IsIntegrallyClosed (AddMonoidAlgebra k (ℕ × ℕ)) :=
    (inferInstance : IsIntegrallyClosed (MvPolynomial (Fin 2) k)).of_equiv
      (polynomialEquiv k).symm.toRingEquiv
  exact (integrallyClosed_gradeZero (evenGrade k)).of_equiv
    (RingEquiv.ofBijective (evenRingHom k)
      ⟨evenRingHom_injective k, evenRingHom_surjective k⟩).symm

private theorem baseStalkNormal (k : Type u) [Field k] (x : X k) :
    IsIntegrallyClosed ((X k).presheaf.stalk x) := by
  letI := baseIntegrallyClosed k
  change PrimeSpectrum (grade k 0) at x
  letI : x.asIdeal.IsPrime := x.isPrime
  exact (isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal) x.asIdeal.primeCompl
    (fun r hr => mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hr (he.symm ▸ x.asIdeal.zero_mem)))).of_equiv
    (Spec.stalkIso (CommRingCat.of (grade k 0)) x).symm.commRingCatIsoToRingEquiv


private def baseIndex (j : Fin 3) : Fin 7 := ⟨j.val, by omega⟩

private theorem baseIndex_degree (j : Fin 3) : degree (generator (baseIndex j)) = 0 := by
  fin_cases j <;> rfl

private def baseMonomial (k : Type u) [Field k] (j : Fin 3) : grade k 0 :=
  ⟨monomial k (baseIndex j), by
    rw [← baseIndex_degree j]
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _⟩

private theorem baseMonomial_ne_zero (k : Type u) [Field k] (j : Fin 3) :
    baseMonomial k j ≠ 0 :=
  fun h => AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero (congrArg Subtype.val h)

private theorem quadric_relation (k : Type u) [Field k] :
    baseMonomial k 1 ^ 2 = baseMonomial k 0 * baseMonomial k 2 := by
  apply Subtype.ext
  change monomial k (baseIndex 1) ^ 2 = monomial k (baseIndex 0) * monomial k (baseIndex 2)
  simp only [monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1

private def chartMap (k : Type u) [Field k] (i : Fin 4) :
    grade k 0 →+* AddMonoidAlgebra k (ℕ × ℕ) :=
  (chartRingHom k i).comp (HomogeneousLocalization.fromZeroRingHom (grade k) _)

private theorem chartMap_injective (k : Type u) [Field k] (i : Fin 4) :
    Function.Injective (chartMap k i) := by
  intro a b h
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injOn _ (fun _ hr _ hs hh =>
    chartNat_inj_same_degree i (hr.trans hs.symm) hh) a.property b.property
  rw [← AddMonoidAlgebra.coeff_mapDomain, ← AddMonoidAlgebra.coeff_mapDomain]
  exact congrArg AddMonoidAlgebra.coeff
    ((chartRingHom_fromZero k i a).symm.trans (h.trans (chartRingHom_fromZero k i b)))

private def pairMonomial (k : Type u) [Field k] (r : ℕ × ℕ) :
    AddMonoidAlgebra k (ℕ × ℕ) := AddMonoidAlgebra.single r 1

private def exponentTable (i : Fin 4) (j : Fin 3) : ℕ × ℕ :=
  ![![(1, 0), (2, 1), (3, 2)], ![(2, 1), (3, 2), (4, 3)],
    ![(1, 2), (1, 3), (1, 4)], ![(2, 1), (1, 1), (0, 1)]] i j

private theorem chartMap_baseMonomial (k : Type u) [Field k] (i : Fin 4) (j : Fin 3) :
    chartMap k i (baseMonomial k j) = pairMonomial k (exponentTable i j) := by
  change chartRingHom k i (HomogeneousLocalization.fromZeroRingHom (grade k) _
    (baseMonomial k j)) = _
  rw [chartRingHom_fromZero]
  change chartBase k i (monomial k (baseIndex j)) = _
  rw [chartBase_monomial]
  congr 1
  fin_cases i <;> fin_cases j <;> decide

private def chartι (k : Type u) [Field k] (i : Fin 4) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ))) ⟶ Y k :=
  Spec.map (CommRingCat.ofHom (chartRingEquiv k i).toRingHom) ≫
    Proj.awayι (grade k) (hgen k i) (genGrade k i) (by decide)

private instance chartι_open (k : Type u) [Field k] (i : Fin 4) :
    IsOpenImmersion (chartι k i) := by
  unfold chartι
  letI : IsIso (CommRingCat.ofHom (chartRingEquiv k i).toRingHom) :=
    (chartRingEquiv k i).toCommRingCatIso.isIso_hom
  infer_instance

private theorem chartι_comp (k : Type u) [Field k] (i : Fin 4) :
    chartι k i ≫ f k = Spec.map (CommRingCat.ofHom (chartMap k i)) := by
  unfold chartι
  rw [Category.assoc]
  change Spec.map _ ≫
    (Proj.awayι (grade k) (hgen k i) (genGrade k i) _ ≫ Proj.toSpecZero (grade k)) = _
  rw [Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private theorem chartι_range (k : Type u) [Field k] (i : Fin 4) :
    (chartι k i).opensRange = Proj.basicOpen (grade k) (hgen k i) := by
  letI : IsIso (CommRingCat.ofHom (chartRingEquiv k i).toRingHom) :=
    (chartRingEquiv k i).toCommRingCatIso.isIso_hom
  ext y
  change y ∈ Set.range (chartι k i) ↔ _
  change y ∈ Set.range ((Proj.awayι (grade k) (hgen k i) (genGrade k i) (by decide)) ∘
    Spec.map (CommRingCat.ofHom (chartRingEquiv k i).toRingHom)) ↔ _
  rw [Set.range_comp,
    Set.range_eq_univ.mpr (Spec.map (CommRingCat.ofHom (chartRingEquiv k i).toRingHom)).surjective,
    Set.image_univ]
  change y ∈ (Proj.awayι (grade k) (hgen k i) (genGrade k i) _).opensRange ↔ _
  rw [Proj.opensRange_awayι]
  rfl

private theorem chartι_preimage (k : Type u) [Field k] (i j : Fin 4) :
    chartι k i ⁻¹ᵁ Proj.basicOpen (grade k) (hgen k j) =
      PrimeSpectrum.basicOpen (pairMonomial k (chartNat i (generator (chartGenerator j)))) := by
  unfold chartι
  rw [Scheme.Hom.comp_preimage]
  change Spec.map _ ⁻¹ᵁ (Proj.awayι (grade k) (hgen k i) (genGrade k i) _ ⁻¹ᵁ
    Proj.basicOpen (grade k) (hgen k j)) = _
  rw [Proj.awayι_preimage_basicOpen _ _ _ (genGrade k j) (by decide)]
  have he : chartRingHom k i (HomogeneousLocalization.Away.isLocalizationElem (genGrade k i)
      (genGrade k j)) = pairMonomial k (chartNat i (generator (chartGenerator j))) := by
    simp only [HomogeneousLocalization.Away.isLocalizationElem, pow_one]
    rw [chartRingHom_mk]
    exact chartBase_monomial k i (chartGenerator j)
  ext z
  change chartRingHom k i (HomogeneousLocalization.Away.isLocalizationElem (genGrade k i)
    (genGrade k j)) ∉ (z : PrimeSpectrum (AddMonoidAlgebra k (ℕ × ℕ))).asIdeal ↔
    pairMonomial k (chartNat i (generator (chartGenerator j))) ∉ z.asIdeal
  rw [he]


private theorem pairMonomial_mul (k : Type u) [Field k] (a b : ℕ × ℕ) :
    pairMonomial k a * pairMonomial k b = pairMonomial k (a + b) := by
  simp only [pairMonomial, AddMonoidAlgebra.single_mul_single, mul_one]

private theorem pairMonomial_pow (k : Type u) [Field k] (a : ℕ × ℕ) (n : ℕ) :
    pairMonomial k a ^ n = pairMonomial k (n • a) := by
  simp only [pairMonomial, AddMonoidAlgebra.single_pow, one_pow]

private def outerChart (b : Bool) : Fin 4 := if b then 3 else 0
private def outerBase (b : Bool) : Fin 3 := if b then 2 else 0

private theorem chartMap_constants (k : Type u) [Field k] (i : Fin 4) (c : k) :
    chartMap k i (baseConstants k c) = AddMonoidAlgebra.single 0 c := by
  change chartRingHom k i (HomogeneousLocalization.fromZeroRingHom (grade k) _
    (baseConstants k c)) = _
  rw [chartRingHom_fromZero]
  have h : ((baseConstants k c : grade k 0) : AddMonoidAlgebra k semigroup) =
      AddMonoidAlgebra.single 0 c := by
    exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (grade k)
      (⟨AddMonoidAlgebra.single 0 c, AddMonoidAlgebra.single_mem_gradeBy _ _ _⟩ : grade k 0))
  rw [h]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

set_option maxHeartbeats 800000 in
private theorem outerChart_localization (k : Type u) [Field k] (b : Bool) :
    Function.Bijective (Localization.awayMap (chartMap k (outerChart b))
      (baseMonomial k (outerBase b))) := by
  let g := chartMap k (outerChart b)
  let r := baseMonomial k (outerBase b)
  let S := Localization.Away r
  let Q := Localization.Away (g r)
  change Function.Bijective (IsLocalization.Away.map S Q g r)
  constructor
  · refine (IsLocalization.Away.map_injective_iff Q (S := S) g r).mpr ?_
    intro a h
    have ha : a = 0 := (chartMap_injective k (outerChart b)) (h.trans (map_zero g).symm)
    exact ⟨0, by rw [ha, mul_zero]⟩
  · apply (IsLocalization.Away.map_surjective_iff S Q g r).mpr
    intro z
    let i := outerChart b
    let r := baseMonomial k (outerBase b)
    change ∃ a n, chartMap k i a = chartMap k i r ^ n * z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, n, ha⟩ := hx
      obtain ⟨a', m, ha'⟩ := hy
      refine ⟨r ^ m * a + r ^ n * a', n + m, ?_⟩
      simp only [map_add, map_mul, map_pow, ha, ha', pow_add]
      ring
    | single p c =>
      let w := baseMonomial k 1
      have hsingle : (AddMonoidAlgebra.single p c : AddMonoidAlgebra k (ℕ × ℕ)) =
          pairMonomial k p * AddMonoidAlgebra.single 0 c := by
        simp [pairMonomial, AddMonoidAlgebra.single_mul_single]
      rw [hsingle]
      cases b
      · refine ⟨w ^ p.2 * r ^ p.1 * baseConstants k c, 2 * p.2, ?_⟩
        simp only [i, r, w, outerChart, outerBase, Bool.false_eq_true, if_false, map_mul,
          map_pow, chartMap_constants, chartMap_baseMonomial, pairMonomial_pow, ← mul_assoc,
          pairMonomial_mul]
        congr 2
        apply Prod.ext <;> simp [exponentTable, nsmul_eq_mul, Prod.fst_add, Prod.snd_add] <;> omega
      · refine ⟨w ^ p.1 * r ^ p.2 * baseConstants k c, p.1, ?_⟩
        simp only [i, r, w, outerChart, outerBase, if_true, map_mul,
          map_pow, chartMap_constants, chartMap_baseMonomial, pairMonomial_pow, ← mul_assoc,
          pairMonomial_mul]
        congr 2
        apply Prod.ext <;> simp [exponentTable, nsmul_eq_mul, Prod.fst_add, Prod.snd_add] <;> omega

private def outerOpen (k : Type u) [Field k] (b : Bool) : (X k).Opens :=
  PrimeSpectrum.basicOpen (baseMonomial k (outerBase b))

private theorem outer_isIso_aux (k : Type u) [Field k] (b : Bool) :
    IsIso ((chartι k (outerChart b) ≫ f k) ∣_ outerOpen k b) := by
  rw [chartι_comp]
  let g := chartMap k (outerChart b)
  let r := baseMonomial k (outerBase b)
  let e := RingEquiv.ofBijective (Localization.awayMap g r) (outerChart_localization k b)
  letI : IsIso (CommRingCat.ofHom (Localization.awayMap g r)) := by
    change IsIso e.toCommRingCatIso.hom
    infer_instance
  exact (Arrow.isIso_iff_isIso_of_isIso (SpecMapRestrictBasicOpenIso
    (CommRingCat.ofHom g) r).hom).mpr inferInstance

private theorem chart_cover_point (k : Type u) [Field k] (y : Y k) :
    ∃ (i : Fin 4) (z : Spec (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ)))), chartι k i z = y := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((Proj.iSup_basicOpen_eq_top' (grade k) (hgen k) (fun i => ⟨1, genGrade k i⟩)
      (adjoinPositive k)).ge (Set.mem_univ y))
  rw [← chartι_range] at hi
  obtain ⟨z, hz⟩ := hi
  exact ⟨i, z, hz⟩

private theorem outer_contains_preimage (k : Type u) [Field k] (b : Bool) :
    f k ⁻¹ᵁ outerOpen k b ≤ (chartι k (outerChart b)).opensRange := by
  intro y hy
  obtain ⟨i, z, rfl⟩ := chart_cover_point k y
  rw [chartι_range]
  change z ∈ chartι k i ⁻¹ᵁ Proj.basicOpen (grade k) (hgen k (outerChart b))
  rw [chartι_preimage]
  change pairMonomial k (chartNat i (generator (chartGenerator (outerChart b)))) ∉
    (z : PrimeSpectrum (AddMonoidAlgebra k (ℕ × ℕ))).asIdeal
  have hz : (chartι k i ≫ f k) z ∈ outerOpen k b := hy
  rw [chartι_comp] at hz
  change baseMonomial k (outerBase b) ∉ (z.comap (chartMap k i)).asIdeal at hz
  change chartMap k i (baseMonomial k (outerBase b)) ∉ z.asIdeal at hz
  rw [chartMap_baseMonomial] at hz
  intro h
  apply hz
  let a := exponentTable i (outerBase b)
  let d := chartNat i (generator (chartGenerator (outerChart b)))
  have hpow : 8 • a = d + (8 * a.1 - d.1, 8 * a.2 - d.2) := by
    cases b <;> fin_cases i <;> decide
  apply z.isPrime.mem_of_pow_mem 8
  rw [pairMonomial_pow, hpow, ← pairMonomial_mul]
  exact z.asIdeal.mul_mem_right _ h

private theorem outer_isIso (k : Type u) [Field k] (b : Bool) :
    IsIso (f k ∣_ outerOpen k b) := by
  let U := outerOpen k b
  let g := chartι k (outerChart b)
  let h := g ∣_ f k ⁻¹ᵁ U
  have hs : Function.Surjective h := by
    intro y
    obtain ⟨z, hz⟩ := outer_contains_preimage k b y.property
    have hz' : z ∈ g ⁻¹ᵁ (f k ⁻¹ᵁ U) := by
      change g z ∈ f k ⁻¹ᵁ U
      rw [show g z = y.1 from hz]
      exact y.property
    exact ⟨⟨z, hz'⟩, Subtype.ext ((morphismRestrict_base_coe g _ ⟨z, hz'⟩).trans hz)⟩
  haveI : IsIso h := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    ext y
    exact ⟨fun _ => trivial, fun _ => hs y⟩)
  haveI : IsIso (h ≫ f k ∣_ U) := by
    change IsIso ((g ∣_ f k ⁻¹ᵁ U) ≫ f k ∣_ U)
    rw [← morphismRestrict_comp]
    exact outer_isIso_aux k b
  exact IsIso.of_isIso_comp_left h (f k ∣_ U)

private theorem fBirational (k : Type u) [Field k] :
    ∃ U : (X k).Opens, Dense (U : Set (X k)) ∧ IsIso (f k ∣_ U) := by
  refine ⟨outerOpen k false, (outerOpen k false).isOpen.dense ?_, outer_isIso k false⟩
  refine ⟨⟨⊥, Ideal.bot_prime⟩, ?_⟩
  exact baseMonomial_ne_zero k _

end

end Counter


noncomputable section

open scoped nonZeroDivisors

private theorem exists_heightOne_denominator {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (z : K) (hz : z ∉ Set.range (algebraMap R K)) :
    ∃ p : Ideal R, p.IsPrime ∧ p.height = 1 ∧
      ∀ r : R, algebraMap R K r * z ∈ Set.range (algebraMap R K) → r ∈ p := by
  let N : Submodule R K := (Algebra.linearMap R K).range
  let π := N.mkQ
  have heq (r : R) (w : K) :
      r ∈ (⊥ : Submodule R (K ⧸ N)).colon {π w} ↔
        algebraMap R K r * w ∈ Set.range (algebraMap R K) := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    rfl
  have hz' : π z ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero (p := N)).mp h)
  obtain ⟨p, hp, hzp⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (π z) hz'
  obtain ⟨hp', w, hw⟩ := isAssociatedPrime_iff.mp hp
  letI : p.IsPrime := hp'
  obtain ⟨y, hy⟩ := N.mkQ_surjective w
  change π y = w at hy
  rw [← hy] at hw
  have hmem (r : R) : r ∈ p ↔ algebraMap R K r * y ∈ Set.range (algebraMap R K) :=
    hw ▸ heq r y
  have hy' : y ∉ Set.range (algebraMap R K) := by
    intro hy'
    apply hp'.ne_top
    rw [Ideal.eq_top_iff_one]
    exact (hmem 1).mpr (by simpa using hy')
  have hp0 : p ≠ ⊥ := by
    obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective R y
    have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb0
    have hb' : algebraMap R K b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hb
    intro hp0
    have hbmem : b ∈ p := (hmem b).2 ⟨a, by
      rw [← hab, mul_comm (algebraMap R K b), div_mul_cancel₀ _ hb']⟩
    exact hb (by simpa [hp0] using hbmem)
  have hheight : p.height ≤ 1 := by
    let M := Submodule.map (Algebra.linearMap R K) p
    have hnot : ¬ ∀ w ∈ M, y * w ∈ M := by
      intro h
      have hM : M ≠ ⊥ := by
        obtain ⟨b, hb, hb'⟩ := (Submodule.ne_bot_iff (p := (p : Submodule R R))).mp hp0
        exact (Submodule.ne_bot_iff (p := M)).mpr ⟨_, ⟨b, hb, rfl⟩,
          IsFractionRing.to_map_eq_zero_iff.not.mpr hb'⟩
      have hfg : M.FG := (IsNoetherian.noetherian (p : Submodule R R)).map (Algebra.linearMap R K)
      have hint := isIntegral_of_smul_mem_submodule M hM hfg y h
      exact hy' (IsIntegrallyClosed.algebraMap_eq_of_integral hint)
    push_neg at hnot
    obtain ⟨_, ⟨b, hb, rfl⟩, hbad⟩ := hnot
    obtain ⟨a, ha⟩ := (hmem b).mp hb
    have ha' : a ∉ p := fun h => hbad ⟨a, h, by rw [mul_comm]; exact ha⟩
    have hbspan : Ideal.span {b} ≤ p := p.span_singleton_le_iff_mem.mpr hb
    apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {b}) p
    refine ⟨⟨hp', hbspan⟩, fun q hq hqp c hc => ?_⟩
    obtain ⟨d, hd⟩ := (hmem c).mp hc
    have hmul : a * c = d * b := by
      apply IsFractionRing.injective R K
      simp only [map_mul, ha, hd]
      ring
    exact (hq.1.mem_or_mem (hmul ▸ q.mul_mem_left d (hq.2 (Ideal.subset_span (Set.mem_singleton b))))).resolve_left
      (fun h => ha' (hqp h))
  refine ⟨p, hp', le_antisymm hheight ?_, fun r hr => hzp ((heq r z).mpr hr)⟩
  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (p.height_eq_zero_iff_eq_bot.not.mpr hp0))


noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace OMA.S_mo_467254

private instance topOpenNonempty {Z : Scheme} [IsIntegral Z] : Nonempty (⊤ : Z.Opens) :=
  ⟨⟨genericPoint Z, trivial⟩⟩

private theorem ord_of_germ_unit {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z]
    {U : Z.Opens} [Nonempty U] (a : Γ(Z, U)) (p : PrimeDivisor Z) (hp : p.1 ∈ U)
    (ha : IsUnit (Z.presheaf.germ U p.1 hp a)) :
    Scheme.ord (Z.germToFunctionField U a) p.1 = 0 := by
  haveI : Ring.KrullDimLE 1 (Z.presheaf.stalk p.1) := krullDimLE_of_coheight_le p.property.le
  have hne : Z.germToFunctionField U a ≠ 0 := by
    intro h
    have h' : a = 0 := Z.germToFunctionField_injective U (h.trans (map_zero _).symm)
    exact ha.ne_zero (by simp [h'])
  rw [Scheme.ord_eq_iff p.property hne, ← Scheme.algebraMap_germ_eq_germToFunctionField _ hp]
  exact Ring.ordFrac_of_isUnit ha

set_option maxHeartbeats 800000 in
private theorem ordSupport_finite {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z] [NoetherianSpace Z]
    (a : Γ(Z, ⊤)) :
    {p : PrimeDivisor Z | Scheme.ord (Z.germToFunctionField ⊤ a) p.1 ≠ 0}.Finite := by
  by_cases ha : a = 0
  · simp [ha]
  let C := (Z.basicOpen a : Set Z)ᶜ
  have hC : IsClosed C := (Z.basicOpen a).isOpen.isClosed_compl
  letI : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  have hη : genericPoint Z ∉ C := by
    change ¬ genericPoint Z ∉ Z.basicOpen a
    rw [not_not, Scheme.mem_basicOpen_top]
    exact isUnit_iff_ne_zero.mpr (fun h =>
      ha (Z.germToFunctionField_injective ⊤ (h.trans (map_zero _).symm)))
  have hfin : (Subtype.val '' genericPoints C : Set Z).Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hpC : p.1 ∈ C := fun h => hp (ord_of_germ_unit a p trivial ((Z.mem_basicOpen_top _ _).mp h))
  let pc : C := ⟨p.1, hpC⟩
  let D := irreducibleComponent pc
  have hD : D ∈ irreducibleComponents C := irreducibleComponent_mem_irreducibleComponents _
  let q : C := hD.1.genericPoint
  have hq : IsGenericPoint q D := hD.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents D hD)
  have hqp : q.1 ⤳ p.1 := (hq.specializes mem_irreducibleComponent).map continuous_subtype_val
  have he : q.1 = p.1 := by
    by_contra hn
    have hpq : p.1 < q.1 := lt_of_le_not_ge (show p.1 ≤ q.1 from hqp)
      (fun hh => hn ((hqp.antisymm (show p.1 ⤳ q.1 from hh)).eq))
    have hqtop : q.1 < (⊤ : Z) := lt_of_le_not_ge le_top fun h =>
      hη (by rw [← ((show q.1 ⤳ genericPoint Z from h).antisymm (genericPoint_specializes q.1)).eq]
             exact q.property)
    have hi := coheight_add_one_le hpq
    have hj := coheight_add_one_le hqtop
    rw [p.property] at hi
    rw [coheight_top, zero_add] at hj
    have hk : (2 : ℕ∞) ≤ coheight q.1 + 1 := calc
      (2 : ℕ∞) = 1 + 1 := by decide
      _ ≤ _ := add_le_add hj le_rfl
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hk.trans hi)
  exact ⟨q, (show closure {q} ∈ irreducibleComponents C by rw [hq.def]; exact hD), he⟩

private def sectionDivisor {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z] [NoetherianSpace Z]
    (a : Γ(Z, ⊤)) : WeilDivisor Z ℤ := by
  classical
  exact Finsupp.onFinset (ordSupport_finite a).toFinset
    (fun p => Scheme.ord (Z.germToFunctionField ⊤ a) p.1)
    (fun p hp => (ordSupport_finite a).mem_toFinset.mpr hp)

private theorem sectionDivisor_apply {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z] [NoetherianSpace Z]
    (a : Γ(Z, ⊤)) (p : PrimeDivisor Z) :
    sectionDivisor a p = Scheme.ord (Z.germToFunctionField ⊤ a) p.1 := rfl

private theorem pullRational_section {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hη : f (genericPoint Y) = genericPoint X) (a : Γ(X, ⊤)) :
    pullRational f hη (X.germToFunctionField ⊤ a) =
      Y.germToFunctionField ⊤ (f.appTop a) := by
  have h₁ := X.presheaf.germ_stalkSpecializes
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial) (Inseparable.of_eq hη).specializes
  have h₂ := f.germ_stalkMap (⊤ : X.Opens) (genericPoint Y) (show f (genericPoint Y) ∈ (⊤ : X.Opens) from trivial)
  change (X.germToFunctionField ⊤ ≫
    (X.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom ≫
    f.stalkMap (genericPoint Y)) a = _
  rw [← Category.assoc, TopCat.Presheaf.stalkCongr_hom, h₁, h₂]
  simp [Scheme.Hom.appTop]
  rfl

open Order TopologicalSpace OMA.S_mo_467254

private theorem dvr_of_coheight {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z]
    (p : PrimeDivisor Z) [IsIntegrallyClosed (Z.presheaf.stalk p.1)] :
    IsDiscreteValuationRing (Z.presheaf.stalk p.1) := by
  haveI : Ring.KrullDimLE 1 (Z.presheaf.stalk p.1) := krullDimLE_of_coheight_le p.2.le
  haveI : Ring.DimensionLEOne (Z.presheaf.stalk p.1) :=
    ⟨fun hP h => h.isMaximal_of_ne_bot hP⟩
  haveI : IsDedekindRing (Z.presheaf.stalk p.1) := ⟨⟩
  haveI : IsDedekindDomain (Z.presheaf.stalk p.1) := ⟨⟩
  have hnf : ¬ IsField (Z.presheaf.stalk p.1) := by
    intro h
    have hh := ringKrullDim_eq_zero_of_isField h
    rw [ringKrullDim_stalk_eq_coheight, p.2] at hh
    exact one_ne_zero hh
  exact ((IsDiscreteValuationRing.TFAE (Z.presheaf.stalk p.1) hnf).out 2 0).mp
    (inferInstance : IsDedekindDomain (Z.presheaf.stalk p.1))

private theorem ord_uniformizer_form {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z]
    (p : PrimeDivisor Z) [IsDiscreteValuationRing (Z.presheaf.stalk p.1)]
    {t : Z.presheaf.stalk p.1} (ht : Irreducible t) (n : ℤ) (v : (Z.presheaf.stalk p.1)ˣ) :
    Scheme.ord (v • algebraMap (Z.presheaf.stalk p.1) Z.functionField t ^ n) p.1 = n := by
  haveI : Ring.KrullDimLE 1 (Z.presheaf.stalk p.1) := krullDimLE_of_coheight_le p.2.le
  rw [Units.smul_def, Algebra.smul_def,
    Scheme.ord_eq_iff p.2 (mul_ne_zero
      (map_ne_zero_iff _ (IsFractionRing.injective (Z.presheaf.stalk p.1) Z.functionField) |>.2 v.ne_zero)
      (zpow_ne_zero _ (map_ne_zero_iff _ (IsFractionRing.injective (Z.presheaf.stalk p.1) Z.functionField) |>.2 ht.ne_zero)))]
  change Ring.ordFrac (Z.presheaf.stalk p.1) _ = _
  rw [map_mul, map_zpow₀, Ring.ordFrac_of_isUnit v.isUnit, Ring.ordFrac_irreducible ht, one_mul]
  rw [← WithZero.exp_zsmul]
  simp
  rfl

private theorem ord_nonneg_iff_mem_stalk {Z : Scheme} [IsIntegral Z] [IsLocallyNoetherian Z]
    (p : PrimeDivisor Z) [IsDiscreteValuationRing (Z.presheaf.stalk p.1)]
    (a : Z.functionField) : 0 ≤ Scheme.ord a p.1 ↔
      a ∈ Set.range (algebraMap (Z.presheaf.stalk p.1) Z.functionField) := by
  by_cases ha : a = 0
  · subst a
    simp
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (R := Z.presheaf.stalk p.1)
  constructor
  · obtain ⟨n, v, rfl⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht ha
    rw [ord_uniformizer_form p ht]
    intro hn
    lift n to ℕ using hn
    exact ⟨v * t ^ n, by simp [Units.smul_def, Algebra.smul_def]⟩
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h => ha (by simp [h])
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr ht
    simpa [Units.smul_def, Algebra.smul_def] using
      (show 0 ≤ Scheme.ord (v • algebraMap (Z.presheaf.stalk p.1) Z.functionField t ^ (n : ℤ)) p.1
      from (ord_uniformizer_form p ht _ _).symm ▸ Int.natCast_nonneg n)

private theorem pullRational_algebraMap {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hη : f (genericPoint Y) = genericPoint X) (y : Y)
    (r : X.presheaf.stalk (f y)) :
    pullRational f hη (algebraMap (X.presheaf.stalk (f y)) X.functionField r) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (f.stalkMap y r) := by
  change (X.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫
    (X.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom ≫
    f.stalkMap (genericPoint Y)) r =
    (f.stalkMap y ≫ Y.presheaf.stalkSpecializes (genericPoint_specializes y)) r
  have hs : X.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom =
      X.presheaf.stalkSpecializes ((genericPoint_specializes y).map f.continuous) :=
    X.presheaf.stalkSpecializes_comp (specializes_of_eq hη)
      (genericPoint_specializes (f y))
  rw [← Category.assoc, hs, f.stalkSpecializes_stalkMap]

private theorem ord_pull_of_iso_stalk {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hη : f (genericPoint Y) = genericPoint X)
    (p : PrimeDivisor Y) (hq : coheight (f p.1) = 1)
    [IsIso (f.stalkMap p.1)] [IsDiscreteValuationRing (X.presheaf.stalk (f p.1))]
    [IsDiscreteValuationRing (Y.presheaf.stalk p.1)]
    {a : X.functionField} (ha : a ≠ 0) :
    Scheme.ord (pullRational f hη a) p.1 = Scheme.ord a (f p.1) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible
    (R := X.presheaf.stalk (f p.1))
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht ha
  rw [ord_uniformizer_form ⟨f p.1, hq⟩ ht]
  let e := (asIso (f.stalkMap p.1)).commRingCatIsoToRingEquiv
  have he : Irreducible (f.stalkMap p.1 t) := ht.map e.toMulEquiv
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, pullRational_algebraMap,
    pullRational_algebraMap]
  exact ord_uniformizer_form p he n (Units.map (f.stalkMap p.1).hom.toMonoidHom v)

private theorem residueDegree_of_iso_stalk {X Y : Scheme} (f : Y ⟶ X) (y : Y)
    [IsIso (f.stalkMap y)] : f.residueDegree y = 1 := by
  letI := (f.residueFieldMap y).hom.toAlgebra
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(f.residueFieldMap y).hom.injective, ?_⟩
  intro a
  obtain ⟨b, rfl⟩ := Y.residue_surjective y a
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.stalkMap y)).2 b
  exact ⟨X.residue (f y) c, DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (Scheme.residue_residueFieldMap f y)) c⟩

private instance affineStalkAlgebra (R : CommRingCat) (x : Spec R) :
    Algebra R ((Spec R).presheaf.stalk x) :=
  StructureSheaf.stalkAlgebra (R := R) (show PrimeSpectrum R from x)

private instance affineStalkLocalization (R : CommRingCat) (x : Spec R) [x.asIdeal.IsPrime] :
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) (show Ideal R from x.asIdeal) :=
  StructureSheaf.IsLocalization.to_stalk (R := R) (show PrimeSpectrum R from x)

private theorem spec_stalk_map {R : CommRingCat} (x : Spec R) (r : R) :
    algebraMap R ((Spec R).presheaf.stalk x) r =
      (Spec R).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso R).inv r) := rfl

private theorem spec_stalk_tower (R : CommRingCat) [IsDomain R] (x : Spec R) :
    IsScalarTower R ((Spec R).presheaf.stalk x) (Spec R).functionField := by
  apply IsScalarTower.of_algebraMap_eq'
  ext r
  change algebraMap R ((Spec R).presheaf.stalk (genericPoint (Spec R))) r =
    (Spec R).presheaf.stalkSpecializes (genericPoint_specializes x)
      (algebraMap R ((Spec R).presheaf.stalk x) r)
  exact (TopCat.Presheaf.germ_stalkSpecializes_apply (Spec R).presheaf (U := ⊤) trivial (genericPoint_specializes x) _).symm

private theorem spec_mem_stalk_of_heightOne {R : CommRingCat} [IsDomain R]
    [IsLocallyNoetherian (Spec R)] (x : Spec R)
    [IsIntegrallyClosed ((Spec R).presheaf.stalk x)] (z : (Spec R).functionField)
    (h : ∀ q : PrimeDivisor (Spec R), q.1 ⤳ x →
      z ∈ Set.range (algebraMap ((Spec R).presheaf.stalk q.1) (Spec R).functionField)) :
    z ∈ Set.range (algebraMap ((Spec R).presheaf.stalk x) (Spec R).functionField) := by
  by_contra hz
  obtain ⟨P, hP, hPh, hPd⟩ := exists_heightOne_denominator z hz
  let S := (Spec R).presheaf.stalk x
  letI : P.IsPrime := hP
  letI : x.asIdeal.IsPrime := x.isPrime
  let q : Spec R := ⟨P.comap (algebraMap R S), hP.comap _⟩
  have hq : coheight q = 1 := by
    rw [← idealHeight_eq_coheight R]
    exact (IsLocalization.height_under x.asIdeal.primeCompl P).trans hPh
  have hqx : q ⤳ x := by
    apply (PrimeSpectrum.le_iff_specializes q x).mp
    change P.comap (algebraMap R S) ≤ x.asIdeal
    rw [← IsLocalization.AtPrime.under_maximalIdeal S x.asIdeal]
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hP.ne_top)
  obtain ⟨a, ha⟩ := h ⟨q, hq⟩ hqx
  change ((Spec R).presheaf.stalk q : Type _) at a
  letI : q.asIdeal.IsPrime := q.isPrime
  letI : IsLocalization q.asIdeal.primeCompl ((Spec R).presheaf.stalk q) := affineStalkLocalization R q
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (M := q.asIdeal.primeCompl) a
  letI := spec_stalk_tower R x
  letI := spec_stalk_tower R q
  apply d.property
  change algebraMap R S (d : R) ∈ P
  apply hPd
  refine ⟨algebraMap R S c, ?_⟩
  let g := algebraMap ((Spec R).presheaf.stalk q) (Spec R).functionField
  change g a = z at ha
  calc
    _ = algebraMap R (Spec R).functionField c :=
      (IsScalarTower.algebraMap_apply R S (Spec R).functionField c).symm
    _ = g (algebraMap R ((Spec R).presheaf.stalk q) c) :=
      IsScalarTower.algebraMap_apply R ((Spec R).presheaf.stalk q) (Spec R).functionField c
    _ = g (a * algebraMap R ((Spec R).presheaf.stalk q) d) := congrArg g hcd.symm
    _ = _ := by
      rw [map_mul, ha, ← IsScalarTower.algebraMap_apply, mul_comm]
      rw [IsScalarTower.algebraMap_apply R S (Spec R).functionField]

private theorem restriction_stalk_iso {X Y : Scheme} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] (y : Y) (hy : f y ∈ U) : IsIso (f.stalkMap y) := by
  let z : (f ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  letI : IsOpenImmersion (f ⁻¹ᵁ U).ι := inferInstance
  letI : IsOpenImmersion U.ι := inferInstance
  letI : IsOpenImmersion (f ∣_ U) := inferInstance
  let e := X.presheaf.stalkCongr (Inseparable.of_eq (morphismRestrict_base_coe f U z))
  change IsIso (f.stalkMap ((f ⁻¹ᵁ U).ι z))
  have h := Scheme.Hom.stalkMap_congr_hom _ _ (morphismRestrict_ι f U) z
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
  have he : U.ι.stalkMap ((f ∣_ U) z) ≫ (f ∣_ U).stalkMap z =
      e.hom ≫ (f.stalkMap ((f ⁻¹ᵁ U).ι z) ≫ (f ⁻¹ᵁ U).ι.stalkMap z) := h
  haveI : IsIso (e.hom ≫ (f.stalkMap ((f ⁻¹ᵁ U).ι z) ≫ (f ⁻¹ᵁ U).ι.stalkMap z)) := he ▸
    (inferInstance : IsIso (U.ι.stalkMap ((f ∣_ U) z) ≫ (f ∣_ U).stalkMap z))
  haveI : IsIso e.hom := inferInstance
  haveI : IsIso (f.stalkMap ((f ⁻¹ᵁ U).ι z) ≫ (f ⁻¹ᵁ U).ι.stalkMap z) :=
    IsIso.of_isIso_comp_left e.hom _
  exact IsIso.of_isIso_comp_right (f.stalkMap ((f ⁻¹ᵁ U).ι z)) ((f ⁻¹ᵁ U).ι.stalkMap z)

private theorem restriction_coheight {X Y : Scheme} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] (y : Y) (hy : f y ∈ U) : coheight (f y) = coheight y := by
  let z : (f ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have h : U.ι ((f ∣_ U) z) = f y := morphismRestrict_base_coe f U z
  rw [← h, coheight_eq_of_isOpenImmersion U.ι, coheight_eq_of_isOpenImmersion (f ∣_ U)]
  exact (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι (x := z)).symm

private theorem restriction_unique {X Y : Scheme} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] (x : X) (hx : x ∈ U) : ∃! y : Y, f y = x := by
  obtain ⟨z, hz⟩ := (f ∣_ U).surjective (⟨x, hx⟩ : U)
  refine ⟨z.1, (morphismRestrict_base_coe f U z).symm.trans (congrArg Subtype.val hz), ?_⟩
  intro y hy
  let w : (f ⁻¹ᵁ U).toScheme := ⟨y, show f y ∈ U by rw [hy]; exact hx⟩
  have hw := (f ∣_ U).isOpenEmbedding.injective (a₁ := w) (a₂ := z) (by
    apply Subtype.ext
    rw [morphismRestrict_base_coe, hz]
    exact hy)
  exact congrArg Subtype.val hw

namespace Counter

private theorem genericEq (k : Type u) [Field k] :
    f k (genericPoint (Y k)) = genericPoint (X k) := by
  let f := f k
  obtain ⟨U, hU, hIso⟩ := fBirational k
  let : IsIso (f ∣_ U) := hIso
  have hRange : (U : Set (X k)) ⊆ Set.range f := by
    intro x hx
    obtain ⟨y, hy⟩ := (f ∣_ U).surjective ⟨x, hx⟩
    exact ⟨y.1, (morphismRestrict_base_coe f U y).symm.trans
      (congrArg Subtype.val hy)⟩
  have hDense : Dense (Set.range f) := hU.mono hRange
  have hImage := (genericPoint_spec (Y k)).image f.continuous
  rw [Set.image_univ, hDense.closure_eq] at hImage
  exact hImage.eq (genericPoint_spec (X k))

private instance baseLocallyNoetherian (k : Type u) [Field k] :
    IsLocallyNoetherian (X k) := LocallyOfFiniteType.isLocallyNoetherian (sX k)

private instance sourceLocallyNoetherian (k : Type u) [Field k] :
    IsLocallyNoetherian (Y k) := LocallyOfFiniteType.isLocallyNoetherian (f k)

private instance sourceCompact (k : Type u) [Field k] : CompactSpace (Y k) := by
  letI : Finite (chartCover k).openCover.I₀ := by change Finite (Fin 4); infer_instance
  letI : ∀ i : (chartCover k).openCover.I₀, CompactSpace ((chartCover k).openCover.X i) :=
    fun i => by
      change Fin 4 at i
      change CompactSpace (Spec (CommRingCat.of (HomogeneousLocalization.Away
        (grade k) (hgen k i))))
      infer_instance
  exact (chartCover k).openCover.compactSpace

private instance baseNoetherian (k : Type u) [Field k] : IsNoetherian (X k) := ⟨⟩

private instance sourceNoetherian (k : Type u) [Field k] : IsNoetherian (Y k) := ⟨⟩

private def baseSection (k : Type u) [Field k] (j : Fin 3) : Γ(X k, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv (baseMonomial k j)

private def pullSection (k : Type u) [Field k] (j : Fin 3) : Γ(Y k, ⊤) :=
  (f k).appTop (baseSection k j)

private def baseRational (k : Type u) [Field k] (j : Fin 3) : (X k).functionField :=
  (X k).germToFunctionField ⊤ (baseSection k j)

private def sourceRational (k : Type u) [Field k] (j : Fin 3) : (Y k).functionField :=
  (Y k).germToFunctionField ⊤ (pullSection k j)

private theorem baseRational_ne_zero (k : Type u) [Field k] (j : Fin 3) :
    baseRational k j ≠ 0 := by
  intro h
  apply baseMonomial_ne_zero k j
  let g := (X k).germToFunctionField ⊤
  change g ((Scheme.ΓSpecIso _).inv (baseMonomial k j)) = 0 at h
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv).1
  apply (X k).germToFunctionField_injective ⊤
  simpa only [map_zero] using h

private theorem pull_baseRational (k : Type u) [Field k] (j : Fin 3) :
    pullRational (f k) (genericEq k) (baseRational k j) =
      sourceRational k j :=
  pullRational_section (f k) (genericEq k) _

private theorem sourceRational_ne_zero (k : Type u) [Field k] (j : Fin 3) :
    sourceRational k j ≠ 0 := by
  rw [← pull_baseRational]
  exact (map_ne_zero_iff _ (pullRational (f k) (genericEq k)).injective).2
    (baseRational_ne_zero k j)

private def counterL (k : Type u) [Field k] : WeilDivisor (Y k) ℤ :=
  Finsupp.zipWith min (by simp) (sectionDivisor (pullSection k 0)) (sectionDivisor (pullSection k 1))

private def counterE (k : Type u) [Field k] : WeilDivisor (Y k) ℚ :=
  Finsupp.zipWith (fun l u : ℤ => (l : ℚ) - (u : ℚ) / 2) (by simp)
    (counterL k) (sectionDivisor (pullSection k 0))

private theorem counterL_apply (k : Type u) [Field k] (p : PrimeDivisor (Y k)) :
    counterL k p = min (Scheme.ord (sourceRational k 0) p.1)
      (Scheme.ord (sourceRational k 1) p.1) := rfl

private theorem counterE_apply (k : Type u) [Field k] (p : PrimeDivisor (Y k)) :
    counterE k p = (counterL k p : ℚ) - (Scheme.ord (sourceRational k 0) p.1 : ℚ) / 2 := rfl

private theorem relative (k : Type u) [Field k] :
    RelativelyQLinearlyEquivalent (f k) (genericEq k) (counterL k) (counterE k) := by
  refine ⟨2, by decide, sectionDivisor (baseSection k 0), fun x =>
    ⟨⊤, trivial, baseRational k 0, baseRational_ne_zero k 0, fun q _ => rfl, ?_⟩⟩
  intro p _
  rw [counterE_apply, pull_baseRational]
  norm_num
  ring

private theorem source_orders_nonneg (k : Type u) [Field k] (j : Fin 3) (p : PrimeDivisor (Y k)) :
    0 ≤ Scheme.ord (sourceRational k j) p.1 := by
  have ha : pullSection k j ≠ 0 := fun h => sourceRational_ne_zero k j (by simp [sourceRational, h])
  have h := Scheme.ord_le_smul (X := Y k) (x := p.1) (U := ⊤) trivial ha (1 : (Y k).functionField)
  have h₁ : Scheme.ord (1 : (Y k).functionField) p.1 = 0 :=
    by simpa only [map_one] using
      (Scheme.ord_of_isUnit (f := (1 : Γ(Y k, ⊤))) isUnit_one (x := p.1) trivial)
  change 0 ≤ Scheme.ord (algebraMap Γ(Y k, ⊤) (Y k).functionField (pullSection k j)) p.1
  simpa [h₁, Algebra.smul_def] using h

private theorem source_orders_relation (k : Type u) [Field k] (p : PrimeDivisor (Y k)) :
    2 * Scheme.ord (sourceRational k 1) p.1 =
      Scheme.ord (sourceRational k 0) p.1 + Scheme.ord (sourceRational k 2) p.1 := by
  let g := ((Y k).germToFunctionField ⊤).hom.comp
    ((f k).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv.hom)
  have h := congrArg g (quadric_relation k)
  rw [map_pow, map_mul] at h
  change sourceRational k 1 ^ 2 = sourceRational k 0 * sourceRational k 2 at h
  rw [pow_two] at h
  have h' := congrArg (fun a : (Y k).functionField => Scheme.ord a p.1) h
  simpa only [Scheme.ord_mul (sourceRational_ne_zero k _) (sourceRational_ne_zero k _), two_mul] using h'

private theorem counterE_nonneg (k : Type u) [Field k] (p : PrimeDivisor (Y k)) :
    0 ≤ counterE k p := by
  have h₀ : (0 : ℚ) ≤ (Scheme.ord (sourceRational k 0) p.1 : ℚ) := by
    exact_mod_cast source_orders_nonneg k 0 p
  have h₂ : (0 : ℚ) ≤ (Scheme.ord (sourceRational k 2) p.1 : ℚ) := by
    exact_mod_cast source_orders_nonneg k 2 p
  have h : (2 : ℚ) * (Scheme.ord (sourceRational k 1) p.1 : ℚ) =
      (Scheme.ord (sourceRational k 0) p.1 : ℚ) +
      (Scheme.ord (sourceRational k 2) p.1 : ℚ) := by
    exact_mod_cast source_orders_relation k p
  rw [counterE_apply, counterL_apply]
  rcases le_total (Scheme.ord (sourceRational k 0) p.1)
    (Scheme.ord (sourceRational k 1) p.1) with he | he
  · rw [min_eq_left he]
    exact sub_nonneg.mpr (by linarith)
  · rw [min_eq_right he]
    exact sub_nonneg.mpr (by linarith)

private theorem chartSection (k : Type u) [Field k] (i : Fin 4) (j : Fin 3) :
    (chartι k i).appTop (pullSection k j) =
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ)))).inv
        (pairMonomial k (exponentTable i j)) := by
  unfold pullSection baseSection
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, chartι_comp]
  change ((Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv ≫
    (Spec.map (CommRingCat.ofHom (chartMap k i))).appTop) (baseMonomial k j) = _
  rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg (Scheme.ΓSpecIso _).inv (chartMap_baseMonomial k i j)


private instance pairDomain (k : Type u) [Field k] : IsDomain (AddMonoidAlgebra k (ℕ × ℕ)) :=
  Function.Injective.isDomain (polynomialEquiv k).toRingHom (polynomialEquiv k).injective

private def axisIndex (b : Bool) : ℕ × ℕ := if b then (0, 1) else (1, 0)

private def axisCoordinate (b : Bool) (m : ℕ × ℕ) : ℕ := if b then m.2 else m.1

private def axisMonomialMap (k : Type u) [Field k] (b : Bool) :
    Multiplicative (ℕ × ℕ) →* AddMonoidAlgebra k (ℕ × ℕ) where
  toFun m := if axisCoordinate b m.toAdd = 0 then pairMonomial k m.toAdd else 0
  map_one' := by cases b <;> simp [axisCoordinate, pairMonomial, AddMonoidAlgebra.one_def]
  map_mul' x y := by
    change (if axisCoordinate b (x.toAdd + y.toAdd) = 0 then _ else _) = _
    have h : axisCoordinate b (x.toAdd + y.toAdd) =
        axisCoordinate b x.toAdd + axisCoordinate b y.toAdd := by cases b <;> rfl
    simp only [h, Nat.add_eq_zero_iff]
    by_cases hx : axisCoordinate b x.toAdd = 0 <;> by_cases hy : axisCoordinate b y.toAdd = 0 <;>
      simp [hx, hy, pairMonomial_mul]

private def axisMap (k : Type u) [Field k] (b : Bool) :
    AddMonoidAlgebra k (ℕ × ℕ) →+* AddMonoidAlgebra k (ℕ × ℕ) :=
  (AddMonoidAlgebra.lift k _ _ (axisMonomialMap k b)).toRingHom

private theorem axisMap_single (k : Type u) [Field k] (b : Bool) (m : ℕ × ℕ) (c : k) :
    axisMap k b (AddMonoidAlgebra.single m c) =
      if axisCoordinate b m = 0 then AddMonoidAlgebra.single m c else 0 := by
  change AddMonoidAlgebra.lift k _ _ (axisMonomialMap k b) (AddMonoidAlgebra.single m c) = _
  rw [AddMonoidAlgebra.lift_single]
  by_cases h : axisCoordinate b m = 0 <;>
    simp [axisMonomialMap, h, pairMonomial, AddMonoidAlgebra.smul_single]

private theorem axisIdeal_ker (k : Type u) [Field k] (b : Bool) :
    Ideal.span ({pairMonomial k (axisIndex b)} : Set (AddMonoidAlgebra k (ℕ × ℕ))) =
      RingHom.ker (axisMap k b) := by
  let J := Ideal.span ({pairMonomial k (axisIndex b)} : Set (AddMonoidAlgebra k (ℕ × ℕ)))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ rfl
    change axisMap k b (AddMonoidAlgebra.single (axisIndex b) 1) = 0
    rw [axisMap_single, if_neg]
    cases b <;> decide
  · suffices h : ∀ z, z - axisMap k b z ∈ J by
      intro z hz
      simpa only [show axisMap k b z = 0 from hz, sub_zero] using h z
    intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [map_add, add_sub_add_comm] using J.add_mem hx hy
    | single m c =>
      rw [axisMap_single]
      split
      · simp
      · rename_i h
        rw [sub_zero]
        have hm : m = axisIndex b + (m - axisIndex b) := by
          cases b <;> apply Prod.ext <;> simp [axisIndex, axisCoordinate] at h ⊢ <;> omega
        nth_rw 1 [hm]
        rw [show AddMonoidAlgebra.single (axisIndex b + (m - axisIndex b)) c =
          pairMonomial k (axisIndex b) * AddMonoidAlgebra.single (m - axisIndex b) c by
            simp [pairMonomial, AddMonoidAlgebra.single_mul_single]]
        exact J.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))

private def axisPoint (k : Type u) [Field k] (b : Bool) :
    PrimeSpectrum (AddMonoidAlgebra k (ℕ × ℕ)) :=
  ⟨RingHom.ker (axisMap k b), RingHom.ker_isPrime _⟩

private theorem axisPoint_mem (k : Type u) [Field k] (b : Bool) (m : ℕ × ℕ) :
    pairMonomial k m ∈ (axisPoint k b).asIdeal ↔ axisCoordinate b m ≠ 0 := by
  change axisMap k b (AddMonoidAlgebra.single m 1) = 0 ↔ _
  rw [axisMap_single]
  by_cases h : axisCoordinate b m = 0 <;> simp [h]

private theorem axisPoint_height (k : Type u) [Field k] (b : Bool) :
    (axisPoint k b).asIdeal.height = 1 := by
  let P := (axisPoint k b).asIdeal
  haveI : P.IsPrime := (axisPoint k b).isPrime
  have he : Ideal.span ({pairMonomial k (axisIndex b)} : Set (AddMonoidAlgebra k (ℕ × ℕ))) = P :=
    axisIdeal_ker k b
  have hn : P ≠ ⊥ := by
    intro h
    have hm := (axisPoint_mem k b (axisIndex b)).2 (by cases b <;> decide)
    rw [show (axisPoint k b).asIdeal = ⊥ from h, Ideal.mem_bot] at hm
    exact AddMonoidAlgebra.single_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0) hm
  letI : IsNoetherianRing (AddMonoidAlgebra k (ℕ × ℕ)) :=
    isNoetherianRing_of_surjective _ _ (polynomialEquiv k).symm.toRingHom (polynomialEquiv k).symm.surjective
  change P.height = 1
  apply le_antisymm
  · rw [← he]
    have hp : (Ideal.span ({pairMonomial k (axisIndex b)} :
        Set (AddMonoidAlgebra k (ℕ × ℕ)))).IsPrime := he.symm ▸ (axisPoint k b).isPrime
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _
      ⟨⟨hp, le_rfl⟩, fun _ h _ => h.2⟩
  · exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn))

private def baseAxis (k : Type u) [Field k] : grade k 0 →+* AddMonoidAlgebra k (ℕ × ℕ) :=
  (axisMap k false).comp
    { toFun := fun a => (evenRingHom k a).val
      map_one' := congrArg Subtype.val (map_one (evenRingHom k))
      map_zero' := congrArg Subtype.val (map_zero (evenRingHom k))
      map_mul' a b := congrArg Subtype.val (map_mul (evenRingHom k) a b)
      map_add' a b := congrArg Subtype.val (map_add (evenRingHom k) a b) }

private theorem baseAxis_monomial (k : Type u) [Field k] (j : Fin 3) :
    baseAxis k (baseMonomial k j) =
      if (planeNat (generator (baseIndex j))).1 = 0 then
        pairMonomial k (planeNat (generator (baseIndex j))) else 0 := by
  change axisMap k false (AddMonoidAlgebra.mapDomain planeNat
    (AddMonoidAlgebra.single (generator (baseIndex j)) 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single, axisMap_single]
  rfl

private theorem baseAxis_ker (k : Type u) [Field k] :
    Ideal.span ({baseMonomial k 0, baseMonomial k 1} : Set (grade k 0)) = RingHom.ker (baseAxis k) := by
  let J := Ideal.span ({baseMonomial k 0, baseMonomial k 1} : Set (grade k 0))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r hr
    rcases hr with rfl | rfl
    all_goals change baseAxis k _ = 0; rw [baseAxis_monomial]; rfl
  · have aux (z : AddMonoidAlgebra k (ℕ × ℕ)) :
      ∃ h : grade k 0, h ∈ J ∧
        (evenRingHom k h).val =
          (DirectSum.decompose (evenGrade k) z 0).val -
            axisMap k false (DirectSum.decompose (evenGrade k) z 0).val := by
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, J.zero_mem, by simp⟩
      | add x y hx hy =>
        obtain ⟨a, ha, he⟩ := hx
        obtain ⟨b, hb, hf⟩ := hy
        refine ⟨a + b, J.add_mem ha hb, ?_⟩
        simp [he, hf, DirectSum.decompose_add, DirectSum.add_apply, add_sub_add_comm]
      | single m c =>
        by_cases hp : parity m = 0
        · have hmem : AddMonoidAlgebra.single m c ∈ evenGrade k 0 := by
            rw [← hp]
            exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
          simp only [DirectSum.decompose_of_mem_same _ hmem, axisMap_single]
          by_cases hm : m.1 = 0
          · exact ⟨0, J.zero_mem, by simp [axisCoordinate, hm]⟩
          · have splitExponent :
                ∃ j : Fin 3, (j = 0 ∨ j = 1) ∧ ∃ n : ℕ × ℕ, parity n = 0 ∧
                  m = planeNat (generator (baseIndex j)) + n := by
              obtain ⟨a, b⟩ := m
              change (a : ZMod 2) + (b : ZMod 2) = 0 at hp
              rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hp
              have hm' : a ≠ 0 := hm
              by_cases h : 2 ≤ a
              · refine ⟨0, Or.inl rfl, (a - 2, b), ?_, ?_⟩
                · change ((a - 2 : ℕ) : ZMod 2) + (b : ZMod 2) = 0
                  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
                  omega
                · change (a, b) = (2, 0) + (a - 2, b)
                  apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> omega
              · refine ⟨1, Or.inr rfl, (a - 1, b - 1), ?_, ?_⟩
                · change ((a - 1 : ℕ) : ZMod 2) + ((b - 1 : ℕ) : ZMod 2) = 0
                  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
                  omega
                · change (a, b) = (1, 1) + (a - 1, b - 1)
                  apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> omega
            obtain ⟨j, hj, n, hn, he⟩ := splitExponent
            have hn' : AddMonoidAlgebra.single n c ∈ evenGrade k 0 := by
              rw [← hn]
              exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
            obtain ⟨a, ha⟩ := evenRingHom_surjective k ⟨_, hn'⟩
            refine ⟨baseMonomial k j * a, J.mul_mem_right _ (Ideal.subset_span ?_), ?_⟩
            · rcases hj with rfl | rfl <;> simp
            · simp only [axisCoordinate, Bool.false_eq_true, if_false, hm, sub_zero, map_mul, ha]
              change AddMonoidAlgebra.mapDomain planeNat (AddMonoidAlgebra.single _ 1) *
                AddMonoidAlgebra.single n c = AddMonoidAlgebra.single m c
              rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul, ← he]
        · rw [DirectSum.decompose_of_mem_ne (evenGrade k)
              (AddMonoidAlgebra.single_mem_gradeBy parity m c) hp]
          exact ⟨0, J.zero_mem, by simp⟩
    intro a ha
    obtain ⟨b, hb, he⟩ := aux (evenRingHom k a).val
    rw [DirectSum.decompose_of_mem_same _ (evenRingHom k a).property] at he
    have hz : axisMap k false (evenRingHom k a).val = 0 := ha
    rw [hz, sub_zero] at he
    simpa only [evenRingHom_injective k (Subtype.ext he)] using hb

private theorem baseIdeal_stalk_radical (k : Type u) [Field k] (q : X k) :
    (Ideal.span ({(X k).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv (baseMonomial k 0)),
      (X k).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv (baseMonomial k 1))} :
      Set ((X k).presheaf.stalk q))).IsRadical := by
  let R := (grade k 0 : Type u)
  let S := (X k).presheaf.stalk q
  letI : Algebra R S := affineStalkAlgebra (CommRingCat.of (grade k 0)) q
  let J := Ideal.span ({baseMonomial k 0, baseMonomial k 1} : Set R)
  letI : J.IsPrime := by change (Ideal.span _).IsPrime; rw [baseAxis_ker]; exact RingHom.ker_isPrime _
  change (Ideal.span ({algebraMap R S (baseMonomial k 0), algebraMap R S (baseMonomial k 1)} :
    Set S)).IsRadical
  rw [← show Ideal.map (algebraMap R S) J = Ideal.span ({algebraMap R S (baseMonomial k 0),
      algebraMap R S (baseMonomial k 1)} : Set S) by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]]
  letI : q.asIdeal.IsPrime := q.isPrime
  letI : IsLocalization q.asIdeal.primeCompl S := affineStalkLocalization (CommRingCat.of (grade k 0)) q
  apply Ideal.radical_eq_iff.mp
  rw [← IsLocalization.map_radical q.asIdeal.primeCompl S, (show J.IsRadical from
    Ideal.IsPrime.isRadical inferInstance).radical]

private theorem vertex_coheight (k : Type u) [Field k] (q : X k)
    (hq : q ∉ outerOpen k false ∧ q ∉ outerOpen k true) : 1 < coheight q := by
  change ¬ (baseMonomial k 0 ∉ q.asIdeal) ∧ ¬ (baseMonomial k 2 ∉ q.asIdeal) at hq
  push_neg at hq
  let J := Ideal.span ({baseMonomial k 0, baseMonomial k 1} : Set (grade k 0))
  letI : J.IsPrime := by change (Ideal.span _).IsPrime; rw [baseAxis_ker]; exact RingHom.ker_isPrime _
  have hw : baseMonomial k 1 ∈ q.asIdeal := by
    apply q.isPrime.mem_of_pow_mem 2
    rw [quadric_relation]
    exact q.asIdeal.mul_mem_right _ hq.1
  have hJ : J < q.asIdeal := by
    apply lt_of_le_of_ne (Ideal.span_le.mpr ?_) ?_
    · exact Set.insert_subset hq.1 (Set.singleton_subset_iff.mpr hw)
    · intro he
      have he' : J = q.asIdeal := he
      have hv : baseMonomial k 2 ∈ J := by rw [he']; exact hq.2
      rw [show J = RingHom.ker (baseAxis k) from baseAxis_ker k] at hv
      change baseAxis k (baseMonomial k 2) = 0 at hv
      rw [baseAxis_monomial] at hv
      exact AddMonoidAlgebra.single_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0) hv
  have hJ0 : J ≠ ⊥ := by
    intro he
    exact baseMonomial_ne_zero k 0 (Ideal.mem_bot.mp (he ▸
      Ideal.subset_span (Set.mem_insert _ _) : baseMonomial k 0 ∈ (⊥ : Ideal (grade k 0))))
  letI : q.asIdeal.IsPrime := q.isPrime
  rw [← idealHeight_eq_coheight]
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hJ
  have h' : 1 ≤ J.height :=
    Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hJ0))
  exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 1 + 1) (show (1 : ℕ∞) + 1 ≤ _ from (add_le_add_left h' 1).trans h)

private theorem source_order_eq_zero_of_outerOpen (k : Type u) [Field k]
    (p : PrimeDivisor (Y k)) (b : Bool) (h : f k p.1 ∈ outerOpen k b) :
    Scheme.ord (sourceRational k (outerBase b)) p.1 = 0 := by
  apply ord_of_germ_unit
  change IsUnit ((Y k).presheaf.germ ⊤ p.1 trivial (pullSection k (outerBase b)))
  rw [← Scheme.mem_basicOpen_top, pullSection, ← Scheme.preimage_basicOpen_top]
  unfold baseSection
  rw [basicOpen_eq_of_affine]
  exact h

private theorem source_orders_off_vertex (k : Type u) [Field k] (p : PrimeDivisor (Y k))
    (hp : ¬ Exceptional (f k) p) :
    Scheme.ord (sourceRational k 0) p.1 = 0 ∨ Scheme.ord (sourceRational k 2) p.1 = 0 := by
  by_cases h₀ : f k p.1 ∈ outerOpen k false
  · exact Or.inl (source_order_eq_zero_of_outerOpen k p false h₀)
  by_cases h₂ : f k p.1 ∈ outerOpen k true
  · exact Or.inr (source_order_eq_zero_of_outerOpen k p true h₂)
  exact (hp (vertex_coheight k (f k p.1) ⟨h₀, h₂⟩)).elim

private theorem counterE_supported (k : Type u) [Field k] (p : PrimeDivisor (Y k))
    (hp : counterE k p ≠ 0) : Exceptional (f k) p := by
  by_contra he
  apply hp
  rw [counterE_apply, counterL_apply]
  rcases source_orders_off_vertex k p he with h₀ | h₂
  · rw [h₀, min_eq_left (source_orders_nonneg k 1 p)]
    norm_num
  · have h := source_orders_relation k p
    rw [h₂, add_zero] at h
    have hw := source_orders_nonneg k 1 p
    rw [min_eq_right (by omega)]
    have h' : (2 : ℚ) * (Scheme.ord (sourceRational k 1) p.1 : ℚ) =
        (Scheme.ord (sourceRational k 0) p.1 : ℚ) := by exact_mod_cast h
    linarith


private theorem sourceStalkNormal (k : Type u) [Field k] (y : Y k) :
    IsIntegrallyClosed ((Y k).presheaf.stalk y) := by
  obtain ⟨i, z, rfl⟩ := chart_cover_point k y
  letI : IsIntegrallyClosed (AddMonoidAlgebra k (ℕ × ℕ)) :=
    (inferInstance : IsIntegrallyClosed (MvPolynomial (Fin 2) k)).of_equiv
      (polynomialEquiv k).symm.toRingEquiv
  letI : z.asIdeal.IsPrime := z.isPrime
  have h := isIntegrallyClosed_of_isLocalization (Localization.AtPrime z.asIdeal)
    z.asIdeal.primeCompl z.asIdeal.primeCompl_le_nonZeroDivisors
  exact (h.of_equiv (Spec.stalkIso _ z).symm.commRingCatIsoToRingEquiv).of_equiv
    (asIso ((chartι k i).stalkMap z)).symm.commRingCatIsoToRingEquiv

private theorem base_near_prime (k : Type u) [Field k] (q : PrimeDivisor (X k)) :
    ∃ b : Bool, q.1 ∈ outerOpen k b := by
  by_contra hn
  push_neg at hn
  have h := vertex_coheight k q.1 ⟨hn false, hn true⟩
  exact (lt_irrefl (1 : ℕ∞)) (show (1 : ℕ∞) < 1 from h.trans_le q.2.le)

private theorem base_order_nonneg (k : Type u) [Field k] (q : PrimeDivisor (X k)) (j : Fin 3) :
    0 ≤ Scheme.ord (baseRational k j) q.1 := by
  letI := baseStalkNormal k q.1
  letI := dvr_of_coheight q
  apply (ord_nonneg_iff_mem_stalk q _).2
  exact ⟨(X k).presheaf.germ ⊤ q.1 trivial (baseSection k j),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := X k) (U := ⊤) (x := q.1) trivial _⟩

private theorem base_order_zero_outer (k : Type u) [Field k] (q : PrimeDivisor (X k))
    (b : Bool) (hb : q.1 ∈ outerOpen k b) :
    Scheme.ord (baseRational k (outerBase b)) q.1 = 0 := by
  apply ord_of_germ_unit
  change IsUnit ((X k).presheaf.germ ⊤ q.1 trivial (baseSection k (outerBase b)))
  rw [← Scheme.mem_basicOpen_top]
  unfold baseSection
  rw [basicOpen_eq_of_affine]
  exact hb

private theorem base_order_relation (k : Type u) [Field k] (q : PrimeDivisor (X k)) :
    2 * Scheme.ord (baseRational k 1) q.1 =
      Scheme.ord (baseRational k 0) q.1 + Scheme.ord (baseRational k 2) q.1 := by
  let g := ((X k).germToFunctionField ⊤).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (grade k 0))).inv.hom
  have h := congrArg g (quadric_relation k)
  rw [map_pow, map_mul] at h
  change baseRational k 1 ^ 2 = baseRational k 0 * baseRational k 2 at h
  rw [pow_two] at h
  have h' := congrArg (fun a : (X k).functionField => Scheme.ord a q.1) h
  simpa only [Scheme.ord_mul (baseRational_ne_zero k _) (baseRational_ne_zero k _), two_mul] using h'

private theorem push_of_unique {X Y : Scheme} (f : Y ⟶ X)
    (L : WeilDivisor Y ℤ) (q : PrimeDivisor X) (p : PrimeDivisor Y)
    (hp : f p.1 = q.1) (hu : ∀ y : Y, f y = q.1 → y = p.1)
    (hd : f.residueDegree p.1 = 1) : pushCoefficient f L q = L p := by
  classical
  unfold pushCoefficient
  rw [Finsupp.sum_eq_single p]
  · simp [hp, hd]
  · intro z hz hn
    have he : f z.1 ≠ q.1 := fun h => hn (Subtype.ext (hu _ h))
    simp [he]
  · intro h
    simp [h]

private theorem push_at (k : Type u) [Field k] (q : PrimeDivisor (X k)) :
    ∃ p : PrimeDivisor (Y k), f k p.1 = q.1 ∧
      (∀ y : Y k, f k y = q.1 → y = p.1) ∧ pushCoefficient (f k) (counterL k) q = counterL k p ∧
      (∀ a : (X k).functionField, a ≠ 0 →
        Scheme.ord (pullRational (f k) (genericEq k) a) p.1 =
          Scheme.ord a q.1) := by
  obtain ⟨b, hb⟩ := base_near_prime k q
  letI := outer_isIso k b
  obtain ⟨y, hfy, hy⟩ := restriction_unique (f k) (outerOpen k b) q.1 hb
  have hmem : f k y ∈ outerOpen k b := hfy ▸ hb
  have hheight : coheight (f k y) = 1 := hfy.symm ▸ q.2
  let p : PrimeDivisor (Y k) := ⟨y, (restriction_coheight (f k) (outerOpen k b) y hmem).symm.trans hheight⟩
  letI : IsIso ((f k).stalkMap y) := restriction_stalk_iso (f k) (outerOpen k b) y hmem
  refine ⟨p, hfy, hy, push_of_unique (f k) (counterL k) q p hfy hy (residueDegree_of_iso_stalk (f k) y), ?_⟩
  intro a ha
  haveI : IsIntegrallyClosed ((X k).presheaf.stalk (f k y)) := baseStalkNormal k _
  haveI : IsIntegrallyClosed ((Y k).presheaf.stalk y) := sourceStalkNormal k _
  letI := dvr_of_coheight (Z := X k) ⟨f k y, hheight⟩
  letI := dvr_of_coheight p
  exact (ord_pull_of_iso_stalk (f k) (genericEq k) p hheight ha).trans
    (congrArg (Scheme.ord a) hfy)

private theorem push_min (k : Type u) [Field k] (q : PrimeDivisor (X k)) :
    pushCoefficient (f k) (counterL k) q =
      min (Scheme.ord (baseRational k 0) q.1) (Scheme.ord (baseRational k 1) q.1) := by
  obtain ⟨p, _, _, hc, ho⟩ := push_at k q
  rw [hc, counterL_apply, ← pull_baseRational, ← pull_baseRational,
    ho _ (baseRational_ne_zero k _), ho _ (baseRational_ne_zero k _)]

private theorem base_order_bounds (k : Type u) [Field k] (q : PrimeDivisor (X k))
    (a : (X k).functionField) (ha : a ≠ 0)
    (h : pushCoefficient (f k) (counterL k) q ≤ Scheme.ord a q.1) :
    0 ≤ Scheme.ord a q.1 ∧ 0 ≤ Scheme.ord (a ^ 2 / baseRational k 0) q.1 := by
  rw [push_min] at h
  have h₀ := base_order_nonneg k q 0
  have h₁ := base_order_nonneg k q 1
  have ha₀ : 0 ≤ Scheme.ord a q.1 := (le_min h₀ h₁).trans h
  refine ⟨ha₀, ?_⟩
  have hdiv : a ^ 2 / baseRational k 0 * baseRational k 0 = a * a := by
    rw [div_mul_cancel₀ _ (baseRational_ne_zero k 0), pow_two]
  have hdiv_ne := div_ne_zero (pow_ne_zero 2 ha) (baseRational_ne_zero k 0)
  have he := congrArg (fun w : (X k).functionField => Scheme.ord w q.1) hdiv
  simp only [Scheme.ord_mul hdiv_ne (baseRational_ne_zero k 0), Scheme.ord_mul ha ha] at he
  obtain ⟨b, hb⟩ := base_near_prime k q
  have hz := base_order_zero_outer k q b hb
  cases b
  · change Scheme.ord (baseRational k 0) q.1 = 0 at hz
    omega
  · change Scheme.ord (baseRational k 2) q.1 = 0 at hz
    have hr := base_order_relation k q
    rw [min_eq_right (by omega)] at h
    omega

private theorem base_stalk_form (k : Type u) [Field k] (U : (X k).Opens)
    (x : X k) (hx : x ∈ U) (a : (X k).functionField) (ha : a ≠ 0)
    (h : ∀ q : PrimeDivisor (X k), q.1 ∈ U → pushCoefficient (f k) (counterL k) q ≤ Scheme.ord a q.1) :
    ∃ r s : (X k).presheaf.stalk x,
      a = algebraMap ((X k).presheaf.stalk x) (X k).functionField
        (r * (X k).presheaf.germ ⊤ x trivial (baseSection k 0) +
          s * (X k).presheaf.germ ⊤ x trivial (baseSection k 1)) := by
  letI := baseStalkNormal k x
  have aux (z : (X k).functionField)
      (hz : ∀ q : PrimeDivisor (X k), q.1 ∈ U → 0 ≤ Scheme.ord z q.1) :
      z ∈ Set.range (algebraMap ((X k).presheaf.stalk x) (X k).functionField) := by
    apply spec_mem_stalk_of_heightOne x z
    intro q hqx
    letI := baseStalkNormal k q.1
    letI := dvr_of_coheight q
    exact (ord_nonneg_iff_mem_stalk q z).1 (hz q (hqx.mem_open U.isOpen hx))
  obtain ⟨r, hr⟩ := aux a (fun q hq => (base_order_bounds k q a ha (h q hq)).1)
  obtain ⟨s, hs⟩ := aux (a ^ 2 / baseRational k 0)
    (fun q hq => (base_order_bounds k q a ha (h q hq)).2)
  let u₀ := (X k).presheaf.germ ⊤ x trivial (baseSection k 0)
  let u₁ := (X k).presheaf.germ ⊤ x trivial (baseSection k 1)
  let g := algebraMap ((X k).presheaf.stalk x) (X k).functionField
  have hmul : r ^ 2 = s * u₀ := by
    apply IsFractionRing.injective ((X k).presheaf.stalk x) (X k).functionField
    change g (r ^ 2) = g (s * u₀)
    have hu₀ : g u₀ = baseRational k 0 :=
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X k) (U := ⊤) (x := x) trivial _
    rw [map_pow, map_mul, hr, hs, hu₀]
    exact (div_mul_cancel₀ _ (baseRational_ne_zero k 0)).symm
  have hrad : (Ideal.span ({u₀, u₁} : Set ((X k).presheaf.stalk x))).IsRadical :=
    baseIdeal_stalk_radical k x
  have hmem : r ∈ Ideal.span ({u₀, u₁} : Set ((X k).presheaf.stalk x)) :=
    (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mp hrad r (by
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨t, w, hw⟩ := Ideal.mem_span_pair.mp hmem
  exact ⟨t, w, hr.symm.trans (congrArg g hw.symm)⟩

private theorem source_ge_of_stalk_form (k : Type u) [Field k] (p : PrimeDivisor (Y k))
    (a : (X k).functionField) (ha : a ≠ 0)
    (r s : (X k).presheaf.stalk (f k p.1))
    (h : a = algebraMap ((X k).presheaf.stalk (f k p.1)) (X k).functionField
      (r * (X k).presheaf.germ ⊤ (f k p.1) trivial (baseSection k 0) +
        s * (X k).presheaf.germ ⊤ (f k p.1) trivial (baseSection k 1))) :
    counterL k p ≤ Scheme.ord (pullRational (f k) (genericEq k) a) p.1 := by
  letI := sourceStalkNormal k p.1
  letI := dvr_of_coheight p
  let g := algebraMap ((Y k).presheaf.stalk p.1) (Y k).functionField
  let g' := algebraMap ((X k).presheaf.stalk (f k p.1)) (X k).functionField
  let φ := pullRational (f k) (genericEq k)
  have hr : 0 ≤ Scheme.ord (φ (g' r)) p.1 :=
    (ord_nonneg_iff_mem_stalk p _).2 ⟨(f k).stalkMap p.1 r,
      (pullRational_algebraMap (f k) (genericEq k) p.1 r).symm⟩
  have hs : 0 ≤ Scheme.ord (φ (g' s)) p.1 :=
    (ord_nonneg_iff_mem_stalk p _).2 ⟨(f k).stalkMap p.1 s,
      (pullRational_algebraMap (f k) (genericEq k) p.1 s).symm⟩
  have e : φ a = φ (g' r) * sourceRational k 0 + φ (g' s) * sourceRational k 1 := by
    have H (j : Fin 3) :
        φ (g' ((X k).presheaf.germ ⊤ (f k p.1) trivial (baseSection k j))) = sourceRational k j :=
      (congrArg φ (Scheme.algebraMap_germ_eq_germToFunctionField (X := X k) (U := ⊤) (x := f k p.1)
        trivial (baseSection k j))).trans (pull_baseRational k j)
    change _ = _ at h
    rw [h]
    simp only [← show algebraMap ((X k).presheaf.stalk (f k p.1)) (X k).functionField = g' from rfl,
      map_add, map_mul]
    exact congrArg₂ (· + ·)
      (congrArg (φ (g' r) * ·) (H 0))
      (congrArg (φ (g' s) * ·) (H 1))
  have he : φ (g' r) * sourceRational k 0 + φ (g' s) * sourceRational k 1 ≠ 0 :=
    e ▸ (map_ne_zero_iff φ φ.injective).2 ha
  change counterL k p ≤ Scheme.ord (φ a) p.1
  rw [counterL_apply, e]
  by_cases hr₀ : φ (g' r) = 0
  · have hs₀ : φ (g' s) ≠ 0 := fun hn => he (by rw [hr₀, hn, zero_mul, zero_mul, add_zero])
    rw [hr₀, zero_mul, zero_add, Scheme.ord_mul hs₀ (sourceRational_ne_zero k 1)]
    exact (min_le_right _ _).trans (by omega)
  by_cases hs₀ : φ (g' s) = 0
  · rw [hs₀, zero_mul, add_zero, Scheme.ord_mul hr₀ (sourceRational_ne_zero k 0)]
    exact (min_le_left _ _).trans (by omega)
  apply le_trans ?_ (Scheme.ord_add he)
  rw [Scheme.ord_mul hr₀ (sourceRational_ne_zero k 0), Scheme.ord_mul hs₀ (sourceRational_ne_zero k 1)]
  exact min_le_min (by omega) (by omega)

private theorem counterL_pushforward (k : Type u) [Field k] :
    PushforwardMatches (f k) (genericEq k) (counterL k) := by
  intro U a ha
  constructor
  · intro h q hq
    obtain ⟨p, hp, _, hc, ho⟩ := push_at k q
    rw [hc, ← ho a ha]
    exact h p (hp ▸ hq)
  · intro h p hp
    obtain ⟨r, s, hs⟩ := base_stalk_form k U (f k p.1) hp a ha h
    exact source_ge_of_stalk_form k p a ha r s hs

private abbrev ChartSpec (k : Type u) [Field k] := Spec (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ)))

private instance chartStalkAlgebra (k : Type u) [Field k] (z : ChartSpec k) :
    Algebra (AddMonoidAlgebra k (ℕ × ℕ)) ((ChartSpec k).presheaf.stalk z) :=
  affineStalkAlgebra (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ))) z

private theorem chartGerm (k : Type u) [Field k] (i : Fin 4) (z : ChartSpec k) (j : Fin 3) :
    (chartι k i).stalkMap z ((Y k).presheaf.germ ⊤ (chartι k i z) trivial (pullSection k j)) =
      algebraMap (AddMonoidAlgebra k (ℕ × ℕ)) ((ChartSpec k).presheaf.stalk z)
        (pairMonomial k (exponentTable i j)) := by
  trans (ChartSpec k).presheaf.germ ⊤ z trivial ((chartι k i).appTop (pullSection k j))
  · exact Scheme.Hom.germ_stalkMap_apply (chartι k i) ⊤ z trivial (pullSection k j)
  rw [chartSection]
  rfl

private theorem sourceRational_germ (k : Type u) [Field k] (y : Y k) (j : Fin 3) :
    algebraMap ((Y k).presheaf.stalk y) (Y k).functionField
      ((Y k).presheaf.germ ⊤ y trivial (pullSection k j)) = sourceRational k j :=
  Scheme.algebraMap_germ_eq_germToFunctionField (X := Y k) (U := ⊤) (x := y) trivial _

private theorem sourceOrderLe (k : Type u) [Field k] (i : Fin 4) (z : ChartSpec k)
    (hz : coheight (chartι k i z) = 1) (j l : Fin 3) (d : ℕ × ℕ)
    (hd : exponentTable i j + d = exponentTable i l) :
    Scheme.ord (sourceRational k j) (chartι k i z) ≤
      Scheme.ord (sourceRational k l) (chartι k i z) := by
  let p : PrimeDivisor (Y k) := ⟨chartι k i z, hz⟩
  let g := algebraMap ((Y k).presheaf.stalk p.1) (Y k).functionField
  letI := sourceStalkNormal k p.1
  letI := dvr_of_coheight p
  let A := algebraMap (AddMonoidAlgebra k (ℕ × ℕ)) ((ChartSpec k).presheaf.stalk z)
  let e := (asIso ((chartι k i).stalkMap z)).commRingCatIsoToRingEquiv
  let t := e.symm (A (pairMonomial k d))
  have hm₀ : (Y k).presheaf.germ ⊤ p.1 trivial (pullSection k l) =
      (Y k).presheaf.germ ⊤ p.1 trivial (pullSection k j) * t := by
    apply e.injective
    change (chartι k i).stalkMap z ((Y k).presheaf.germ ⊤ (chartι k i z) trivial (pullSection k l)) = e (_ * t)
    rw [map_mul, show e t = _ from e.apply_symm_apply (A (pairMonomial k d))]
    change _ = (chartι k i).stalkMap z ((Y k).presheaf.germ ⊤ (chartι k i z) trivial (pullSection k j)) * A _
    rw [chartGerm, chartGerm, ← map_mul, pairMonomial_mul, hd]
  have hm : sourceRational k l = sourceRational k j * g t := by
    have h := congrArg g hm₀
    rw [map_mul] at h
    exact (sourceRational_germ k p.1 l).symm.trans
      (h.trans (congrArg (· * g t) (sourceRational_germ k p.1 j)))
  have ht : g t ≠ 0 := fun he => sourceRational_ne_zero k l (by rw [hm, he, mul_zero])
  have hle : 0 ≤ Scheme.ord (g t) p.1 := (ord_nonneg_iff_mem_stalk p _).2 ⟨t, rfl⟩
  change Scheme.ord (sourceRational k j) p.1 ≤ Scheme.ord (sourceRational k l) p.1
  rw [hm, Scheme.ord_mul (sourceRational_ne_zero k j) ht]
  omega

private theorem local_orders_comparable (k : Type u) [Field k] (y : Y k) :
    ∃ V : (Y k).Opens, y ∈ V ∧
      ((∀ p : PrimeDivisor (Y k), p.1 ∈ V →
        Scheme.ord (sourceRational k 0) p.1 ≤ Scheme.ord (sourceRational k 1) p.1) ∨
       (∀ p : PrimeDivisor (Y k), p.1 ∈ V →
        Scheme.ord (sourceRational k 1) p.1 ≤ Scheme.ord (sourceRational k 0) p.1)) := by
  obtain ⟨i, z, rfl⟩ := chart_cover_point k y
  refine ⟨(chartι k i).opensRange, ⟨z, rfl⟩, ?_⟩
  suffices h : (∃ d : ℕ × ℕ, exponentTable i 0 + d = exponentTable i 1) ∨
      (∃ d : ℕ × ℕ, exponentTable i 1 + d = exponentTable i 0) by
    rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
    · left
      rintro ⟨p, hp⟩ ⟨q, rfl⟩
      exact sourceOrderLe k i q hp 0 1 d hd
    · right
      rintro ⟨p, hp⟩ ⟨q, rfl⟩
      exact sourceOrderLe k i q hp 1 0 d hd
  fin_cases i
  · exact Or.inl ⟨(1, 1), by decide⟩
  · exact Or.inl ⟨(1, 1), by decide⟩
  · exact Or.inl ⟨(0, 1), by decide⟩
  · exact Or.inr ⟨(1, 0), by decide⟩

set_option maxHeartbeats 500000 in
private theorem central_orders (k : Type u) [Field k] :
    ∃ p : PrimeDivisor (Y k),
      Scheme.ord (sourceRational k 0) p.1 = 2 ∧ Scheme.ord (sourceRational k 1) p.1 = 3 := by
  let z : ChartSpec k := axisPoint k false
  have hz : coheight z = 1 := (idealHeight_eq_coheight _ z).symm.trans (axisPoint_height k false)
  let p : PrimeDivisor (Y k) :=
    ⟨chartι k 1 z, (coheight_eq_of_isOpenImmersion (chartι k 1)).trans hz⟩
  letI := sourceStalkNormal k p.1
  letI := dvr_of_coheight p
  letI : z.asIdeal.IsPrime := z.isPrime
  let R := AddMonoidAlgebra k (ℕ × ℕ)
  let S := (ChartSpec k).presheaf.stalk z
  letI : Algebra R S := chartStalkAlgebra k z
  let A := algebraMap R S
  letI : IsLocalization z.asIdeal.primeCompl S := affineStalkLocalization (CommRingCat.of R) z
  let e := (asIso ((chartι k 1).stalkMap z)).commRingCatIsoToRingEquiv
  let t := e.symm (A (pairMonomial k (1, 0)))
  let w := e.symm (A (pairMonomial k (0, 1)))
  have hI : Ideal.span ({A (pairMonomial k (1, 0))} : Set S) = IsLocalRing.maximalIdeal S := by
    rw [← Set.image_singleton, ← Ideal.map_span]
    change Ideal.map A (Ideal.span {pairMonomial k (axisIndex false)}) = _
    rw [axisIdeal_ker]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S) z.asIdeal
  have ht : Irreducible t := by
    have ht₀ : A (pairMonomial k (1, 0)) ≠ 0 :=
      fun h => AddMonoidAlgebra.single_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)
        (IsLocalization.injective S z.asIdeal.primeCompl_le_nonZeroDivisors (h.trans (map_zero A).symm))
    exact (IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ ht₀ hI.symm).map
      e.symm.toMulEquiv
  have hw : IsUnit w := (IsLocalization.AtPrime.isUnit_to_map_iff S z.asIdeal _).2
    (fun h => (axisPoint_mem k false (0, 1)).1 h rfl) |>.map e.symm.toRingHom
  let g := algebraMap ((Y k).presheaf.stalk p.1) (Y k).functionField
  have hm (j : Fin 3) (n m : ℕ) (h : exponentTable 1 j = (n, m)) :
      sourceRational k j = g (t ^ n * w ^ m) := by
    have he : (Y k).presheaf.germ ⊤ p.1 trivial (pullSection k j) = t ^ n * w ^ m := by
      apply e.injective
      change (chartι k 1).stalkMap z ((Y k).presheaf.germ ⊤ (chartι k 1 z) trivial (pullSection k j)) = _
      rw [chartGerm, h, map_mul, map_pow, map_pow,
        show e t = _ from e.apply_symm_apply (A (pairMonomial k (1, 0))),
        show e w = _ from e.apply_symm_apply (A (pairMonomial k (0, 1))),
        ← map_pow, ← map_pow, ← map_mul, pairMonomial_pow, pairMonomial_pow, pairMonomial_mul]
      congr 2
      simp
    exact (sourceRational_germ k p.1 j).symm.trans (congrArg g he)
  have ho (j : Fin 3) (n m : ℕ) (h : exponentTable 1 j = (n, m)) :
      Scheme.ord (sourceRational k j) p.1 = n := by
    rw [hm j n m h]
    obtain ⟨v, hv⟩ := hw.pow m
    rw [← hv]
    have he : g (t ^ n * (v : (Y k).presheaf.stalk p.1)) = v • g t ^ (n : ℤ) := by
      rw [Units.smul_def, Algebra.smul_def, zpow_natCast, map_mul, map_pow, mul_comm]
    rw [he]
    exact ord_uniformizer_form p ht n v
  exact ⟨p, ho 0 2 1 (by decide), ho 1 3 2 (by decide)⟩

private theorem counterL_cartier (k : Type u) [Field k] : IsCartier (counterL k) := by
  intro y
  obtain ⟨V, hy, h | h⟩ := local_orders_comparable k y
  · exact ⟨V, hy, sourceRational k 0, sourceRational_ne_zero k 0,
      fun p hp => (counterL_apply k p).trans (min_eq_left (h p hp))⟩
  · exact ⟨V, hy, sourceRational k 1, sourceRational_ne_zero k 1,
      fun p hp => (counterL_apply k p).trans (min_eq_right (h p hp))⟩


private abbrev chartAxisPoint (k : Type u) [Field k] (b : Bool) : ChartSpec k := axisPoint k b

private theorem axisPoint_specializes (k : Type u) [Field k] (b : Bool) (z : ChartSpec k) :
    chartAxisPoint k b ⤳ z ↔ pairMonomial k (axisIndex b) ∈ z.asIdeal := by
  refine (PrimeSpectrum.le_iff_specializes (axisPoint k b) z).symm.trans ?_
  change (axisPoint k b).asIdeal ≤ z.asIdeal ↔ _
  rw [← show Ideal.span {pairMonomial k (axisIndex b)} = (axisPoint k b).asIdeal from
    axisIdeal_ker k b]
  exact Ideal.span_le.trans Set.singleton_subset_iff

private theorem pairMonomial_mem_iff (k : Type u) [Field k] (z : ChartSpec k) (m : ℕ × ℕ) :
    pairMonomial k m ∈ z.asIdeal ↔
      (m.1 ≠ 0 ∧ pairMonomial k (axisIndex false) ∈ z.asIdeal) ∨
      (m.2 ≠ 0 ∧ pairMonomial k (axisIndex true) ∈ z.asIdeal) := by
  have he : pairMonomial k m =
      pairMonomial k (axisIndex false) ^ m.1 * pairMonomial k (axisIndex true) ^ m.2 := by
    rw [pairMonomial_pow, pairMonomial_pow, pairMonomial_mul]
    congr 1
    ext <;> simp [axisIndex]
  rw [he, z.isPrime.mul_mem_iff_mem_or_mem]
  have h (b : Bool) (n : ℕ) :
      pairMonomial k (axisIndex b) ^ n ∈ z.asIdeal ↔ n ≠ 0 ∧
        pairMonomial k (axisIndex b) ∈ z.asIdeal := by
    cases n with
    | zero => simp [z.isPrime.one_notMem]
    | succ n =>
      simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and]
      exact ⟨z.isPrime.mem_of_pow_mem _, fun hm => Ideal.pow_mem_of_mem _ hm _ (Nat.succ_pos _)⟩
  rw [h, h]

private def axisAllowed (i : Fin 4) (b : Bool) : Prop :=
  axisCoordinate b (exponentTable i 0) ≠ 0 ∧ axisCoordinate b (exponentTable i 2) ≠ 0

private theorem fiber_vertex (k : Type u) [Field k] (i : Fin 4) (z : ChartSpec k) :
    (f k (chartι k i z) ∉ outerOpen k false ∧ f k (chartι k i z) ∉ outerOpen k true) ↔
      ∃ b : Bool, axisAllowed i b ∧ chartAxisPoint k b ⤳ z := by
  have h (b : Bool) : f k (chartι k i z) ∉ outerOpen k b ↔
      pairMonomial k (exponentTable i (outerBase b)) ∈ z.asIdeal := by
    change (chartι k i ≫ f k) z ∉ outerOpen k b ↔ _
    rw [chartι_comp]
    change (¬ chartMap k i (baseMonomial k (outerBase b)) ∉ z.asIdeal) ↔ _
    rw [not_not, chartMap_baseMonomial]
  rw [h false, h true, pairMonomial_mem_iff k z (exponentTable i (outerBase false)),
    pairMonomial_mem_iff k z (exponentTable i (outerBase true)), Bool.exists_bool]
  rw [axisPoint_specializes, axisPoint_specializes]
  fin_cases i
  · change ((1 ≠ 0 ∧ _ ) ∨ (0 ≠ 0 ∧ _)) ∧ ((3 ≠ 0 ∧ _) ∨ (2 ≠ 0 ∧ _)) ↔
      ((1 ≠ 0 ∧ 3 ≠ 0) ∧ _) ∨ ((0 ≠ 0 ∧ 2 ≠ 0) ∧ _)
    norm_num <;> tauto
  · change ((2 ≠ 0 ∧ _) ∨ (1 ≠ 0 ∧ _)) ∧ ((4 ≠ 0 ∧ _) ∨ (3 ≠ 0 ∧ _)) ↔
      ((2 ≠ 0 ∧ 4 ≠ 0) ∧ _) ∨ ((1 ≠ 0 ∧ 3 ≠ 0) ∧ _)
    norm_num
  · change ((1 ≠ 0 ∧ _) ∨ (2 ≠ 0 ∧ _)) ∧ ((1 ≠ 0 ∧ _) ∨ (4 ≠ 0 ∧ _)) ↔
      ((1 ≠ 0 ∧ 1 ≠ 0) ∧ _) ∨ ((2 ≠ 0 ∧ 4 ≠ 0) ∧ _)
    norm_num
  · change ((2 ≠ 0 ∧ _) ∨ (1 ≠ 0 ∧ _)) ∧ ((0 ≠ 0 ∧ _) ∨ (1 ≠ 0 ∧ _)) ↔
      ((2 ≠ 0 ∧ 0 ≠ 0) ∧ _) ∨ ((1 ≠ 0 ∧ 1 ≠ 0) ∧ _)
    norm_num <;> tauto

private theorem exceptional_iff_vertex (k : Type u) [Field k] (p : PrimeDivisor (Y k)) :
    Exceptional (f k) p ↔
      f k p.1 ∉ outerOpen k false ∧ f k p.1 ∉ outerOpen k true := by
  refine ⟨fun h => ⟨?_, ?_⟩, vertex_coheight k _⟩
  · intro hp
    letI := outer_isIso k false
    have he := restriction_coheight (f k) (outerOpen k false) p.1 hp
    unfold Exceptional at h
    rw [he, p.2] at h
    exact (lt_irrefl (1 : ℕ∞)) h
  · intro hp
    letI := outer_isIso k true
    have he := restriction_coheight (f k) (outerOpen k true) p.1 hp
    unfold Exceptional at h
    rw [he, p.2] at h
    exact (lt_irrefl (1 : ℕ∞)) h

private def chartAxis (k : Type u) [Field k] (i : Fin 4) (b : Bool) : PrimeDivisor (Y k) :=
  ⟨chartι k i (axisPoint k b), (coheight_eq_of_isOpenImmersion (chartι k i)).trans
    ((idealHeight_eq_coheight (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ))) _).symm.trans
      (axisPoint_height k b))⟩

private theorem chartAxis_exceptional (k : Type u) [Field k] (i : Fin 4) (b : Bool)
    (hb : axisAllowed i b) : Exceptional (f k) (chartAxis k i b) :=
  (exceptional_iff_vertex k _).2 ((fiber_vertex k i (axisPoint k b)).2 ⟨b, hb, specializes_rfl⟩)

private theorem exceptional_locus (k : Type u) [Field k] :
    ∀ y : Y k, (¬ ∃ U : (X k).Opens, f k y ∈ U ∧ IsIso (f k ∣_ U)) ↔
      Nonempty (ExceptionalComponentsAt (f k) y) := by
  intro y
  constructor
  · intro hn
    have h (b : Bool) : f k y ∉ outerOpen k b := fun hb => hn ⟨_, hb, outer_isIso k b⟩
    obtain ⟨i, z, rfl⟩ := chart_cover_point k y
    obtain ⟨b, hb, hz⟩ := (fiber_vertex k i z).1 ⟨h false, h true⟩
    exact ⟨⟨chartAxis k i b, chartAxis_exceptional k i b hb, hz.map (chartι k i).continuous⟩⟩
  · rintro ⟨p, hp, hpy⟩ ⟨U, hy, hIso⟩
    letI := hIso
    have hh := restriction_coheight (f k) U p.1 ((hpy.map (f k).continuous).mem_open U.isOpen hy)
    unfold Exceptional at hp
    rw [hh, p.2] at hp
    exact (lt_irrefl (1 : ℕ∞)) hp

private theorem chartAxis_repr (k : Type u) [Field k] (i : Fin 4) (z : ChartSpec k)
    (p : ExceptionalComponentsAt (f k) (chartι k i z)) :
    ∃ b : Bool, p.1 = chartAxis k i b ∧ chartAxisPoint k b ⤳ z := by
  have hmem := p.2.2.mem_open (chartι k i).opensRange.isOpen (show chartι k i z ∈
    (chartι k i).opensRange from ⟨z, rfl⟩)
  obtain ⟨q, hq⟩ := hmem
  have hqh : coheight q = 1 := (coheight_eq_of_isOpenImmersion (chartι k i)).symm.trans
    ((congrArg coheight hq).trans p.1.2)
  obtain ⟨b, _, hb⟩ := (fiber_vertex k i q).1 (by rw [hq]; exact (exceptional_iff_vertex k p.1).1 p.2.1)
  have hqp : q = axisPoint k b := by
    have hh : q.asIdeal.height = 1 := (idealHeight_eq_coheight _ q).trans hqh
    have hle : (axisPoint k b).asIdeal ≤ q.asIdeal :=
      (PrimeSpectrum.le_iff_specializes (axisPoint k b) q).mpr hb
    by_contra hne
    letI : q.asIdeal.IsPrime := q.isPrime
    letI : (axisPoint k b).asIdeal.IsPrime := (axisPoint k b).isPrime
    have ht := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne hle (fun he => hne (PrimeSpectrum.ext he.symm)))
    rw [axisPoint_height k b, hh] at ht
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) ht
  refine ⟨b, Subtype.ext (hq.symm.trans (congrArg (chartι k i) hqp)), ?_⟩
  change q = chartAxisPoint k b at hqp
  rw [← hqp]
  apply (chartι k i).isOpenEmbedding.isInducing.specializes_iff.mp
  rw [hq]
  exact p.2.2

private theorem affineSpecializationKernel {R : CommRingCat} {x y : Spec R} (h : x ⤳ y)
    [y.asIdeal.IsPrime] [x.asIdeal.IsPrime] :
    RingHom.ker ((Spec R).presheaf.stalkSpecializes h ≫ (Spec R).residue x).hom =
      Ideal.map (algebraMap R ((Spec R).presheaf.stalk y)) x.asIdeal := by
  let g := ((Spec R).presheaf.stalkSpecializes h ≫ (Spec R).residue x).hom
  let Y := (Spec R).presheaf.stalk y
  let X := (Spec R).presheaf.stalk x
  letI : IsLocalization y.asIdeal.primeCompl Y := affineStalkLocalization R y
  letI : IsLocalization x.asIdeal.primeCompl X := affineStalkLocalization R x
  have he : (RingHom.ker g).comap (algebraMap R Y) = x.asIdeal := by
    ext r
    change (g (algebraMap R Y r) = 0) ↔ _
    have hg : g (algebraMap R Y r) = (Spec R).residue x (algebraMap R X r) := by
      change (Spec R).residue x ((Spec R).presheaf.stalkSpecializes h
        (algebraMap R Y r)) = _
      exact congrArg ((Spec R).residue x) (TopCat.Presheaf.germ_stalkSpecializes_apply
        (Spec R).presheaf (U := ⊤) trivial h ((Scheme.ΓSpecIso R).inv r))
    rw [hg]
    exact (IsLocalRing.residue_eq_zero_iff _).trans
      (IsLocalization.AtPrime.to_map_mem_maximal_iff X x.asIdeal r)
  change RingHom.ker g = _
  rw [← he]
  exact (IsLocalization.map_under y.asIdeal.primeCompl Y (RingHom.ker g)).symm

private theorem chartSpecializationKernel (k : Type u) [Field k] (i : Fin 4)
    (z z' : ChartSpec k) (h : z' ⤳ z) :
    RingHom.ker ((Y k).presheaf.stalkSpecializes (h.map (chartι k i).continuous) ≫
        (Y k).residue (chartι k i z')).hom =
      (RingHom.ker ((ChartSpec k).presheaf.stalkSpecializes h ≫ (ChartSpec k).residue z').hom).comap
        ((chartι k i).stalkMap z).hom := by
  let g := chartι k i
  ext r
  change (Y k).residue (g z') ((Y k).presheaf.stalkSpecializes (h.map g.continuous) r) = 0 ↔
    (ChartSpec k).residue z' ((ChartSpec k).presheaf.stalkSpecializes h (g.stalkMap z r)) = 0
  rw [← g.stalkSpecializes_stalkMap_apply z' z h r]
  have he := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (Scheme.residue_residueFieldMap g z')) ((Y k).presheaf.stalkSpecializes (h.map g.continuous) r)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at he
  rw [← he]
  exact (map_eq_zero_iff _ (g.residueFieldMap z').hom.injective).symm

private theorem comap_span_stalkMap (k : Type u) [Field k] (i : Fin 4)
    (z : ChartSpec k) (t : (Y k).presheaf.stalk (chartι k i z)) :
    (Ideal.span {((chartι k i).stalkMap z) t}).comap ((chartι k i).stalkMap z).hom =
      Ideal.span {t} := by
  let g := ((chartι k i).stalkMap z).hom
  change (Ideal.span {g t}).comap g = _
  rw [← Set.image_singleton (f := g), ← Ideal.map_span]
  exact Ideal.comap_map_of_bijective _
    (ConcreteCategory.bijective_of_isIso ((chartι k i).stalkMap z))

private theorem polynomial_axisIndex (k : Type u) [Field k] (b : Bool) :
    polynomialEquiv k (pairMonomial k (axisIndex b)) = MvPolynomial.X (if b then 1 else 0) := by
  rw [show polynomialEquiv k (pairMonomial k (axisIndex b)) =
    AddMonoidAlgebra.single (polynomialExponents (axisIndex b)) 1 from
    AddMonoidAlgebra.domCongr_single _ _ _]
  congr 1
  cases b <;> ext j <;> fin_cases j <;> simp [polynomialExponents, axisIndex]

private theorem polynomial_axis_pair (b c : Bool) :
    (if b then (1 : Fin 2) else 0) = (if c then 1 else 0) ↔ b = c := by
  cases b <;> cases c <;> decide

private theorem cotangentFunctional {R : Type u} [CommRing R] [IsLocalRing R]
    (D : R →+* TrivSqZeroExt (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R))
    (hD : ∀ r, (D r).fst = IsLocalRing.residue R r) :
    ∃ F : (IsLocalRing.maximalIdeal R).Cotangent →ₗ[IsLocalRing.ResidueField R]
        IsLocalRing.ResidueField R,
      ∀ t : IsLocalRing.maximalIdeal R, F ((IsLocalRing.maximalIdeal R).toCotangent t) = (D t).snd := by
  let I := IsLocalRing.maximalIdeal R
  let K := IsLocalRing.ResidueField R
  have hz (r : I) : (D r).fst = 0 := (hD r).trans ((IsLocalRing.residue_eq_zero_iff _).2 r.2)
  let l : I →ₗ[R] K :=
    { toFun := fun r => (D r).snd
      map_add' := fun a b => by
        change (D ((a : R) + (b : R))).snd = _
        rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a b => by
        change (D (a * (b : R))).snd = a • (D b).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hz, hD]
        simp [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq] }
  let l' := Ideal.Cotangent.lift l (fun a b => by
    change (D ((a : R) * (b : R))).snd = 0
    rw [map_mul, TrivSqZeroExt.snd_mul, hz, hz]
    simp)
  refine ⟨{ toFun := l', map_add' := l'.map_add, map_smul' := ?_ }, fun t => rfl⟩
  intro c t
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := R) c
  change l' (algebraMap R K r • t) = algebraMap R K r • l' t
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]

private theorem chartAxisFunctional (k : Type u) [Field k] (i : Fin 4) (z : ChartSpec k)
    (e : (Y k).presheaf.stalk (chartι k i z) ≃+* (ChartSpec k).presheaf.stalk z)
    (b : Bool) (hb : pairMonomial k (axisIndex b) ∈ z.asIdeal) :
    ∃ D : (Y k).presheaf.stalk (chartι k i z) →+*
        TrivSqZeroExt (IsLocalRing.ResidueField ((Y k).presheaf.stalk (chartι k i z)))
          (IsLocalRing.ResidueField ((Y k).presheaf.stalk (chartι k i z))),
      (∀ r, (D r).fst = IsLocalRing.residue _ r) ∧
      (∀ c : Bool, (D (e.symm (algebraMap (AddMonoidAlgebra k (ℕ × ℕ))
        ((ChartSpec k).presheaf.stalk z) (pairMonomial k (axisIndex c))))).snd =
        if b = c then 1 else 0) := by
  classical
  let R := AddMonoidAlgebra k (ℕ × ℕ)
  let S := (ChartSpec k).presheaf.stalk z
  let T := (Y k).presheaf.stalk (chartι k i z)
  let K := IsLocalRing.ResidueField T
  letI : Algebra R S := chartStalkAlgebra k z
  letI : z.asIdeal.IsPrime := z.isPrime
  letI : IsLocalization z.asIdeal.primeCompl S := affineStalkLocalization (CommRingCat.of R) z
  let A := algebraMap R S
  let res := (IsLocalRing.residue T).comp e.symm.toRingHom
  let ev := (res.comp A).comp (polynomialEquiv k).symm.toRingHom
  let idx : Bool → Fin 2 := fun c => if c then 1 else 0
  let coord : Fin 2 → TrivSqZeroExt K K :=
    fun j => if j = idx b then TrivSqZeroExt.inr 1 else TrivSqZeroExt.inl (ev (MvPolynomial.X j))
  let g := (MvPolynomial.eval₂Hom
     ((TrivSqZeroExt.inlHom K K).comp (ev.comp MvPolynomial.C)) coord).comp (polynomialEquiv k).toRingHom
  have hres (r : R) : res (A r) = 0 ↔ r ∈ z.asIdeal := by
    change IsLocalRing.residue T (e.symm (A r)) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_map_iff e.symm, ← mem_nonunits_iff,
      ← IsLocalRing.mem_maximalIdeal]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff S z.asIdeal r
  have hzer : ev (MvPolynomial.X (idx b)) = 0 := by
    change res (A ((polynomialEquiv k).symm (MvPolynomial.X (idx b)))) = _
    rw [← polynomial_axisIndex k b, AlgEquiv.symm_apply_apply]
    exact (hres _).2 hb
  let fst := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hg : fst.comp g = res.comp A := by
    have hh : fst.comp (MvPolynomial.eval₂Hom
        ((TrivSqZeroExt.inlHom K K).comp (ev.comp MvPolynomial.C)) coord) = ev := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change (MvPolynomial.eval₂Hom _ coord (MvPolynomial.C a)).fst = _
        rw [MvPolynomial.eval₂Hom_C]
        rfl
      · intro j
        change (MvPolynomial.eval₂Hom _ coord (MvPolynomial.X j)).fst = _
        rw [MvPolynomial.eval₂Hom_X']
        by_cases h : j = idx b
        · subst j
          simp [coord, hzer]
        · simp [coord, h]
    rw [show fst.comp g = (fst.comp (MvPolynomial.eval₂Hom _ coord)).comp
      (polynomialEquiv k).toRingHom from rfl, hh]
    apply RingHom.ext
    intro r
    change res (A ((polynomialEquiv k).symm ((polynomialEquiv k) r))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hu (r : z.asIdeal.primeCompl) : IsUnit (g r) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    have he := DFunLike.congr_fun hg (r : R)
    change (g r).fst = res (A r) at he
    exact he.trans_ne ((hres _).not.mpr r.2)
  let G := IsLocalization.lift (M := z.asIdeal.primeCompl) (S := S) hu
  have hG : fst.comp G = res := by
    apply IsLocalization.ringHom_ext z.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change fst (G (A r)) = res (A r)
    rw [IsLocalization.lift_eq]
    exact DFunLike.congr_fun hg r
  refine ⟨G.comp e.toRingHom, ?_, ?_⟩
  · intro r
    change fst (G (e r)) = _
    rw [show fst (G (e r)) = res (e r) from DFunLike.congr_fun hG (e r)]
    change IsLocalRing.residue T (e.symm (e r)) = _
    rw [e.symm_apply_apply]
  · intro c
    change (G (e (e.symm (A (pairMonomial k (axisIndex c)))))).snd = _
    rw [e.apply_symm_apply, IsLocalization.lift_eq]
    change (MvPolynomial.eval₂Hom _ coord (polynomialEquiv k (pairMonomial k (axisIndex c)))).snd = _
    rw [polynomial_axisIndex, MvPolynomial.eval₂Hom_X']
    by_cases hbc : b = c
    · subst c
      simp [coord, idx]
    · have hcb : idx c ≠ idx b := fun he => hbc ((polynomial_axis_pair c b).mp he).symm
      simp [coord, idx] at hcb ⊢
      simp [hcb, hbc]

private theorem specializationResidue_congr (Y : Scheme) {x x' z : Y}
    (h : x = x') (hx : x ⤳ z) (hx' : x' ⤳ z) (r : Y.presheaf.stalk z) :
    (Y.residue x) (Y.presheaf.stalkSpecializes hx r) = 0 ↔
    (Y.residue x') (Y.presheaf.stalkSpecializes hx' r) = 0 := by
  subst x'
  rfl

set_option maxHeartbeats 500000 in
private theorem crossings (k : Type u) [Field k] : ExceptionalComponentsCrossNormally (f k) := by
  classical
  intro y
  obtain ⟨i, z, rfl⟩ := chart_cover_point k y
  let g := chartι k i
  let T := (Y k).presheaf.stalk (g z)
  let S := (ChartSpec k).presheaf.stalk z
  let K := IsLocalRing.ResidueField T
  let I := IsLocalRing.maximalIdeal T
  let A := algebraMap (AddMonoidAlgebra k (ℕ × ℕ)) S
  let e := (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv
  let P := ExceptionalComponentsAt (f k) (g z)
  choose b he hs using (chartAxis_repr k i z)
  have hb (p : P) : pairMonomial k (axisIndex (b p)) ∈ z.asIdeal :=
    (axisPoint_specializes k _ z).1 (hs p)
  have hbinj : Function.Injective b := by
    intro p q h
    apply Subtype.ext
    exact (he p).trans ((congrArg (chartAxis k i) h).trans (he q).symm)
  let t (p : P) : I := ⟨e.symm (A (pairMonomial k (axisIndex (b p)))), by
    change _ ∈ IsLocalRing.maximalIdeal T
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff e.symm]
    letI : z.asIdeal.IsPrime := z.isPrime
    letI : IsLocalization z.asIdeal.primeCompl S := affineStalkLocalization
      (CommRingCat.of (AddMonoidAlgebra k (ℕ × ℕ))) z
    exact fun h => (IsLocalization.AtPrime.isUnit_to_map_iff S z.asIdeal _).1 h (hb p)⟩
  refine ⟨t, ?_, ?_⟩
  · intro p
    have hz' : (chartAxisPoint k (b p)).asIdeal.IsPrime := (axisPoint k (b p)).isPrime
    have hz : z.asIdeal.IsPrime := z.isPrime
    let z' := chartAxisPoint k (b p)
    have hkernel := chartSpecializationKernel k i z z' (hs p)
    have hY : g z' = p.1.1 := congrArg Subtype.val (he p).symm
    have htarget : RingHom.ker ((Y k).presheaf.stalkSpecializes
        ((hs p).map g.continuous) ≫ (Y k).residue (g z')).hom =
        RingHom.ker ((Y k).presheaf.stalkSpecializes p.2.2 ≫ (Y k).residue p.1.1).hom := by
      ext r
      exact specializationResidue_congr (Y k) hY _ _ r
    rw [← htarget, hkernel, affineSpecializationKernel (hs p)]
    change _ = (Ideal.map A (axisPoint k (b p)).asIdeal).comap (g.stalkMap z).hom
    rw [← show Ideal.span {pairMonomial k (axisIndex (b p))} =
      (axisPoint k (b p)).asIdeal from axisIdeal_ker k (b p), Ideal.map_span, Set.image_singleton]
    have hte : (g.stalkMap z) (t p).val = A (pairMonomial k (axisIndex (b p))) :=
      e.apply_symm_apply _
    rw [← hte, comap_span_stalkMap]
  · apply linearIndependent_iff'.mpr
    intro s a ha p hp
    obtain ⟨D, hD, hD'⟩ := chartAxisFunctional k i z e (b p) (hb p)
    obtain ⟨F, hF⟩ := cotangentFunctional D hD
    have hf (q : P) : F (I.toCotangent (t q)) = if p = q then 1 else 0 := by
      rw [hF]
      exact (hD' (b q)).trans (if_congr hbinj.eq_iff rfl rfl)
    change ∑ q ∈ s, a q • I.toCotangent (t q) = 0 at ha
    have hsum : ∑ q ∈ s, a q * (if p = q then 1 else 0) = 0 := by
      calc
        _ = ∑ q ∈ s, F (a q • I.toCotangent (t q)) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [← hf q, map_smul, smul_eq_mul]
        _ = F (∑ q ∈ s, a q • I.toCotangent (t q)) := (map_sum F _ _).symm
        _ = 0 := by rw [ha, map_zero]
    rw [Finset.sum_eq_single p] at hsum
    · simpa using hsum
    · intro q _ hqp
      simp [Ne.symm hqp]
    · exact fun hn => (hn hp).elim

private theorem logResolution (k : Type u) [Field k] : IsLogResolution (sX k) (f k) :=
  ⟨fProper k, fSmooth k, fBirational k, exceptional_locus k, crossings k⟩

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467254.main) := by
  intro h
  let k := AlgebraicClosure (ULift.{_} ℚ)
  open Counter in
  have hf := @h k _ _ (X k) (Y k) (sX k) _ _ _ _ _
    (baseStalkNormal k) (f k) (logResolution k) (counterL k) (counterE k)
    (counterL_cartier k) (counterE_nonneg k) (counterE_supported k) (relative k)
    (counterL_pushforward k)
  open Counter in
  obtain ⟨p, h₀, h₁⟩ := central_orders k
  have hfloor := hf p
  rw [Counter.counterE_apply, Counter.counterL_apply, h₀, h₁] at hfloor
  norm_num at hfloor
