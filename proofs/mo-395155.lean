import OMAStatements.S_mo_395155

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

private lemma away_restr {R : Type} [CommRing R] (U : (Spec (CommRingCat.of R)).Opens)
    (hU : IsAffineOpen U) (r : R) (hr : PrimeSpectrum.basicOpen r ≤ U) :
    ∃ g : Γ(Spec (CommRingCat.of R),U) →+* Localization.Away r,
      g.comp (Spec.preimage hU.fromSpec).hom = algebraMap R (Localization.Away r) := by
  let a := CommRingCat.ofHom (algebraMap R (Localization.Away r))
  have incl : Set.range (Spec.map a) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨q,rfl⟩
    apply hr
    change algebraMap R (Localization.Away r) r ∉ q.asIdeal
    exact fun h => q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit r))
  let g := IsOpenImmersion.lift hU.fromSpec (Spec.map a) incl
  refine ⟨(Spec.preimage g).hom,?_⟩
  have he := congrArg Spec.preimage (IsOpenImmersion.lift_fac hU.fromSpec (Spec.map a) incl)
  rw [Spec.preimage_comp,Spec.preimage_map] at he
  exact congrArg CommRingCat.Hom.hom he

private lemma affine_extends {R : Type} [CommRing R] [IsDomain R] (U : (Spec (CommRingCat.of R)).Opens)
    (hU : IsAffineOpen U) (r s : R) (hr : Prime r) (hs : s ≠ 0) (hrs : ¬ r ∣ s)
    (h1 : PrimeSpectrum.basicOpen r ≤ U) (h2 : PrimeSpectrum.basicOpen s ≤ U) : U = ⊤ := by
  classical
  let S := Γ(Spec (CommRingCat.of R), U)
  let j : R →+* S := (Spec.preimage hU.fromSpec).hom
  obtain ⟨g,hg⟩ := away_restr U hU r h1
  obtain ⟨h,hh⟩ := away_restr U hU s h2
  let K := FractionRing R
  let ι := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  have un (a : R) (ha : a ≠ 0) : IsUnit (ι a) := isUnit_iff_ne_zero.mpr
    (fun he => ha (hinj (he.trans (map_zero ι).symm)))
  let fr : Localization.Away r →+* K := IsLocalization.Away.lift r (un r hr.ne_zero)
  let fs : Localization.Away s →+* K := IsLocalization.Away.lift s (un s hs)
  have ar (a : R) : fr (algebraMap R _ a) = ι a := IsLocalization.Away.lift_eq _ _ _
  have as' (a : R) : fs (algebraMap R _ a) = ι a := IsLocalization.Away.lift_eq _ _ _
  let k := fr.comp g
  have kj (a : R) : k (j a) = ι a := by
    change fr ((g.comp j) a) = _
    rw [show g.comp j = _ from hg,ar]
  have hj (a : R) : fs (h (j a)) = ι a := by
    change fs ((h.comp j) a) = _
    rw [show h.comp j = _ from hh,as']
  have agree : k = fs.comp h := by
    let a := CommRingCat.ofHom k
    let b := CommRingCat.ofHom (fs.comp h)
    have he : Spec.map a ≫ hU.fromSpec = Spec.map b ≫ hU.fromSpec := by
      rw [← Spec.map_preimage hU.fromSpec,← Spec.map_comp,← Spec.map_comp]
      congr 1
      ext x
      exact (kj x).trans (hj x).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hU.fromSpec).mp he))
  have integral (z : S) : ∃ t : R, ι t = k z := by
    obtain ⟨m,x,hx⟩ := IsLocalization.Away.surj r (g z)
    obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj s (h z)
    have hx' : k z * ι r ^ m = ι x := by simpa only [k,RingHom.comp_apply,map_mul,map_pow,ar] using congrArg fr hx
    have hy' : k z * ι s ^ n = ι y := by
      rw [agree]; simpa only [RingHom.comp_apply,map_mul,map_pow,as'] using congrArg fs hy
    have cross : x * s^n = y * r^m := by
      apply hinj
      simp only [map_mul,map_pow,← hx',← hy']
      ring
    have hd : r^m ∣ x := hr.pow_dvd_of_dvd_mul_right m (fun H => hrs (hr.dvd_of_dvd_pow H))
      ⟨y,by rw [cross,mul_comm]⟩
    obtain ⟨t,ht⟩ := hd
    refine ⟨t,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero m (un r hr.ne_zero).ne_zero)
    rw [hx',ht,map_mul,map_pow,mul_comm]
  choose l hl using integral
  let back : S →+* R :=
    { toFun := l
      map_one' := hinj (by rw [hl,map_one,map_one])
      map_zero' := hinj (by rw [hl,map_zero,map_zero])
      map_add' := fun x y => hinj (by rw [hl,map_add,map_add,hl,hl])
      map_mul' := fun x y => hinj (by rw [hl,map_mul,map_mul,hl,hl]) }
  have sec : (Spec.map (CommRingCat.ofHom back)) ≫ hU.fromSpec = 𝟙 _ := by
    rw [← Spec.map_preimage hU.fromSpec,← Spec.map_comp,← Spec.map_id]
    congr 1
    ext x
    exact hinj ((hl (j x)).trans (kj x))
  apply top_unique
  intro x _
  change x ∈ (U : Set (Spec (CommRingCat.of R)))
  rw [← hU.range_fromSpec]
  refine ⟨Spec.map (CommRingCat.ofHom back) x,?_⟩
  exact congrArg (fun f : Spec (CommRingCat.of R) ⟶ _ => f x) sec
open OMA.S_mo_395155

private abbrev Plane := MvPolynomial Bool ℂ
private abbrev rX : Plane := MvPolynomial.X false
private abbrev sX : Plane := MvPolynomial.X true

-- X is the identity, and Y has the two parameters as its off-diagonal entries.
private def entry (b : Bool) (i j : Fin 2) : Plane :=
  if b then (if i=j then 0 else if i=0 then rX else sX) else (if i=j then 1 else 0)

private def rawSlice : Poly 2 →+* Plane :=
  (MvPolynomial.aeval (fun ij : Bool × Fin 2 × Fin 2 => entry ij.1 ij.2.1 ij.2.2)).toRingHom

private lemma raw_X (b : Bool) (i j : Fin 2) :
    rawSlice (genericMatrix 2 b i j) = entry b i j := by simp [rawSlice,genericMatrix]

private def sliceMap : Coord 2 →+* Plane := Ideal.Quotient.lift _ rawSlice (by
  have hPrime : (RingHom.ker rawSlice).IsPrime := RingHom.ker_isPrime rawSlice
  apply hPrime.radical_le_iff.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change rawSlice (_ - _) = 0
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,raw_X,entry])

private lemma slice_prod (i j : Fin 2) : sliceMap (productMatrix 2 i j) = entry true i j := by
  change rawSlice ((genericMatrix 2 false * genericMatrix 2 true) i j) = _
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,raw_X,entry]

private lemma slice_det (v : Fin 2 → Coord 2) :
    sliceMap (cyclicDet 2 v) = sX*(sliceMap (v 0))^2 - rX*(sliceMap (v 1))^2 := by
  unfold cyclicDet
  rw [Matrix.det_fin_two (fun i j : Fin 2 => Matrix.mulVec ((productMatrix 2) ^ (j : ℕ)) v i)]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,slice_prod,entry,Matrix.one_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_395155.main := by
  classical
  intro h
  let f := Spec.map (CommRingCat.ofHom sliceMap)
  let U := f ⁻¹ᵁ regularLocus 2
  have ha : IsAffineOpen U := (h 2 (by decide)).preimage f
  have mem (q : PrimeSpectrum Plane) : q ∈ U ↔ ∃ v : Fin 2 → Coord 2,
      sliceMap (cyclicDet 2 v) ∉ q.asIdeal := by
    change PrimeSpectrum.comap sliceMap q ∈ regularLocus 2 ↔ _
    exact TopologicalSpace.Opens.mem_iSup
  have hu : U = ⊤ := by
    apply affine_extends U ha rX sX MvPolynomial.X_prime (MvPolynomial.X_ne_zero true)
      (by simpa [rX,sX,MvPolynomial.X_dvd_X] : ¬rX ∣ sX)
    · intro q hq
      apply (mem q).mpr
      refine ⟨![0,1],?_⟩
      rw [slice_det]
      simpa using (show rX ∉ q.asIdeal from hq)
    · intro q hq
      apply (mem q).mpr
      refine ⟨![1,0],?_⟩
      rw [slice_det]
      simpa using (show sX ∉ q.asIdeal from hq)
  let o : Plane →+* ℂ := MvPolynomial.eval (fun _ => 0)
  let q : PrimeSpectrum Plane := ⟨RingHom.ker o,RingHom.ker_isPrime o⟩
  obtain ⟨v,hv⟩ := (mem q).mp (hu ▸ TopologicalSpace.Opens.mem_top q)
  apply hv
  change o (sliceMap (cyclicDet 2 v)) = 0
  simp [slice_det,o,rX,sX]
