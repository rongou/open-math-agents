import OMAStatements.S_mo_446138

open OMA.S_mo_446138 MvPolynomial

private theorem span_singleton_le_of_mem {A : Type} [CommRing A]
    {I : Ideal A} {x : A} (hx : x ∈ I) : Ideal.span {x} ≤ I :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)

private theorem generator_mem {ι R : Type} [CommRing R]
    {E : Set (ι →₀ ℕ)} {a : ι →₀ ℕ} (ha : a ∈ E) :
    monomial a (1 : R) ∈ monomialIdeal E :=
  Ideal.subset_span ⟨a, ha, rfl⟩

private theorem monic_mem {ι R : Type} [CommRing R] [Nontrivial R]
    {E : Set (ι →₀ ℕ)} {a : ι →₀ ℕ} :
    monomial a (1 : R) ∈ monomialIdeal E ↔ ∃ b ∈ E, b ≤ a := by
  classical
  simp [monomialIdeal, mem_ideal_span_monomial_image, support_monomial, one_ne_zero]

private theorem monomial_dvd_iff_support {ι R : Type} [CommRing R]
    {a : ι →₀ ℕ} {p : MvPolynomial ι R} :
    monomial a 1 ∣ p ↔ ∀ b ∈ p.support, a ≤ b := by
  classical
  rw [← Ideal.mem_span_singleton]
  have h := mem_ideal_span_monomial_image (x := p) (s := {a})
  simpa using h

private theorem order_formula {ι R : Type} [CommRing R] [IsDomain R]
    {E : Set (ι →₀ ℕ)} (hE : E.Nonempty) (i : ι) (n : ℕ) :
    monomialIdeal (R := R) E ≤ Ideal.span {X i ^ n} ↔ n ≤ rayOrder E i := by
  classical
  rw [monomialIdeal, Ideal.span_le, rayOrder, le_csInf_iff (OrderBot.bddBelow _) (hE.image _)]
  simp [Set.subset_def, X_pow_eq_monomial,
    Ideal.mem_span_singleton, monomial_one_dvd_monomial_one, Finsupp.single_le_iff]

private theorem principal_criterion {ι R : Type} [CommRing R] [IsDomain R]
    {E : Set (ι →₀ ℕ)} (hE : E.Nonempty) :
    (monomialIdeal (R := R) E).IsPrincipal ↔ ∃ a ∈ E, ∀ b ∈ E, a ≤ b := by
  classical
  constructor
  · rintro ⟨p, hp₀⟩
    have hp : Ideal.span {p} = monomialIdeal E := hp₀.symm
    clear hp₀
    obtain ⟨b, hb⟩ := hE
    have hpdiv : p ∣ monomial b (1 : R) := Ideal.mem_span_singleton.mp
      (hp.symm ▸ generator_mem hb)
    have hpdiv' : p ∣ monomial b (1 : R) * 1 := by simpa using hpdiv
    obtain ⟨a, u, _, hu, rfl⟩ := dvd_monomial_mul_iff_exists.mp hpdiv'
    rw [Ideal.span_singleton_mul_right_unit (isUnit_of_dvd_one hu)] at hp
    have ha : monomial a (1 : R) ∈ monomialIdeal E := by
      rw [← hp]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨a', ha', hle⟩ := monic_mem.mp ha
    refine ⟨a', ha', fun c hc => hle.trans ?_⟩
    have hdiv : monomial a (1 : R) ∣ monomial c 1 := Ideal.mem_span_singleton.mp
      (hp.symm ▸ generator_mem hc)
    exact monomial_one_dvd_monomial_one.mp hdiv
  · rintro ⟨a, ha, hmin⟩
    refine ⟨monomial a (1 : R), ?_⟩
    change monomialIdeal E = Ideal.span {monomial a (1 : R)}
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨b, hb, rfl⟩
      exact Ideal.mem_span_singleton.mpr
        (monomial_one_dvd_monomial_one.mpr (hmin b hb))
    · exact span_singleton_le_of_mem (generator_mem ha)

private theorem squarefree_radical {ι R : Type} [CommRing R] [IsDomain R]
    (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ 1) :
    (Ideal.span {monomial a (1 : R)}).IsRadical := by
  classical
  intro p hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hp
  rw [Ideal.mem_span_singleton, monomial_dvd_iff_support]
  have hdiv := Ideal.mem_span_singleton.mp hn
  intro d hd i
  by_cases hi : a i = 0
  · simp [hi]
  · have hxi : (X i : MvPolynomial ι R) ∣ monomial a 1 :=
      X_dvd_monomial.mpr (Or.inr hi)
    have hxp : (X i : MvPolynomial ι R) ∣ p :=
      (X_prime (R := R)).dvd_of_dvd_pow (hxi.trans hdiv)
    have hmon : monomial (Finsupp.single i 1) (1 : R) ∣ p := by
      simpa only [← X_pow_eq_monomial, pow_one] using hxp
    have hin := Finsupp.single_le_iff.mp (monomial_dvd_iff_support.mp hmon d hd)
    have hai := ha i
    omega

private theorem chart_apply (c : Cone) (m : Fin 3 → ℕ) (i : Fin 3) :
    chartExponent c m i = (∑ j, m j * scaledRay (c i) j) / 4 := by
  simp [chartExponent]

private theorem support_apply (c : Cone) (i : Fin 3) :
    supportExponent c i = if 0 < scaledRay (c i) 0 then 1 else 0 := by
  simp [supportExponent]

private theorem exponent_apply (a b c : ℕ) (i : Fin 3) :
    exponents a b c i = (![a, b, c] : Fin 3 → ℕ) i := by
  simp [exponents]

private theorem pairing_integral (m : Fin 3 → ℕ) (hm : m ∈ sourceIdealExponents)
    (r : Ray) : (∑ j, m j * scaledRay r j) % 4 = 0 := by
  have hc := hm.2
  fin_cases r <;> simp [Fin.sum_univ_three, scaledRay] <;> omega

private theorem support_le_chart (c : Cone) (m : Fin 3 → ℕ) (hm : m ∈ sourceIdealExponents) :
    supportExponent c ≤ chartExponent c m := by
  intro i
  rw [support_apply, chart_apply]
  split_ifs with hi
  · have hm0 := hm.1
    have hp := Nat.mul_pos hm0 hi
    have hmod := pairing_integral m hm (c i)
    rw [Fin.sum_univ_three] at hmod ⊢
    omega
  · exact Nat.zero_le _

private theorem support_radical (R : Type) [CommRing R] [IsDomain R] (c : Cone) :
    (monomialIdeal (R := R) (chartExponents c)).radical =
      Ideal.span {monomial (supportExponent c) (1 : R)} := by
  refine le_antisymm ?_ ?_
  · refine (squarefree_radical _ (fun i => by rw [support_apply]; split <;> omega)).radical_le_iff.mpr ?_
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton.mpr (monomial_one_dvd_monomial_one.mpr (support_le_chart c m hm))
  · apply span_singleton_le_of_mem
    apply Ideal.mem_radical_iff.mpr
    refine ⟨4, ?_⟩
    rw [monomial_pow, one_pow]
    apply monic_mem.mpr
    have hsource : ![4, 0, 0] ∈ sourceIdealExponents := by
      change 0 < 4 ∧ (4 + 2 * 0 + 3 * 0) % 4 = 0
      decide
    refine ⟨chartExponent c ![4, 0, 0], ⟨_, hsource, rfl⟩, ?_⟩
    intro i
    have hchart : chartExponent c ![4, 0, 0] i = scaledRay (c i) 0 := by
      rw [chart_apply, Fin.sum_univ_three]
      change (4 * scaledRay (c i) 0 + 0 * scaledRay (c i) 1 + 0 * scaledRay (c i) 2) / 4 =
        scaledRay (c i) 0
      omega
    rw [Finsupp.smul_apply, nsmul_eq_mul, support_apply, hchart]
    have hlim : scaledRay (c i) 0 ≤ 4 := by
      generalize c i = r
      fin_cases r <;> decide
    split_ifs <;> omega

private theorem bad_one : exponents 1 1 1 ∈ chartExponents badCone := by
  refine ⟨![1, 0, 1], ?_, ?_⟩
  · change 0 < 1 ∧ (1 + 2 * 0 + 3 * 1) % 4 = 0
    decide
  · ext i
    rw [chart_apply, exponent_apply]
    fin_cases i <;> rfl

private theorem bad_two : exponents 0 1 2 ∈ chartExponents badCone := by
  refine ⟨![2, 1, 0], ?_, ?_⟩
  · change 0 < 2 ∧ (2 + 2 * 1 + 3 * 0) % 4 = 0
    decide
  · ext i
    rw [chart_apply, exponent_apply]
    fin_cases i <;> rfl

private theorem bad_bounds {a : Fin 3 →₀ ℕ} (ha : a ∈ chartExponents badCone) :
    exponents 1 1 1 ≤ a ∨ exponents 0 1 2 ≤ a := by
  obtain ⟨m, hm, rfl⟩ := ha
  have hm0 := hm.1
  have hA := pairing_integral m hm 3
  have hB := pairing_integral m hm 4
  simp [scaledRay, Fin.sum_univ_three] at hA hB
  have hf : chartExponent badCone m 0 = m 2 := by
    simp [chart_apply, badCone, scaledRay, Fin.sum_univ_three, Nat.mul_comm]
  have hg : chartExponent badCone m 1 = (m 0 + m 1 * 2 + m 2 * 3) / 4 := by
    simp [chart_apply, badCone, scaledRay, Fin.sum_univ_three]
  have hh : chartExponent badCone m 2 = (m 0 * 3 + m 1 * 2 + m 2) / 4 := by
    simp [chart_apply, badCone, scaledRay, Fin.sum_univ_three]
  by_cases hz : m 2 = 0
  · right
    intro i
    fin_cases i
    · exact Nat.zero_le _
    · change 1 ≤ chartExponent badCone m 1
      rw [hg]
      omega
    · change 2 ≤ chartExponent badCone m 2
      rw [hh]
      omega
  · left
    intro i
    fin_cases i
    · change 1 ≤ chartExponent badCone m 0
      rw [hf]
      omega
    · change 1 ≤ chartExponent badCone m 1
      rw [hg]
      omega
    · change 1 ≤ chartExponent badCone m 2
      rw [hh]
      omega

private theorem concrete (R : Type) [CommRing R] [IsDomain R] :
    let I := monomialIdeal (R := R) (chartExponents badCone)
    I = Ideal.span {monomial (exponents 1 1 1) (1 : R), monomial (exponents 0 1 2) 1} ∧
    ¬ I.IsPrincipal ∧
    monomial (supportExponent badCone) 1 ∈ I.radical ∧
    monomial (supportExponent badCone) 1 ∉ I ∧
    (∀ i, rayOrder (chartExponents badCone) i = exponents 0 1 1 i) := by
  dsimp only
  have hs : supportExponent badCone = exponents 0 1 1 := by
    ext i
    rw [support_apply, exponent_apply]
    fin_cases i <;> rfl
  have hleft : ¬ exponents 1 1 1 ≤ exponents 0 1 1 := by
    intro h
    have h0 := h (0 : Fin 3)
    simp [exponent_apply] at h0
  have hright : ¬ exponents 0 1 2 ≤ exponents 0 1 1 := by
    intro h
    have h2 := h (2 : Fin 3)
    simp [exponent_apply] at h2
  have hboth (a : Fin 3 →₀ ℕ) (ha : a ≤ exponents 1 1 1) (hb : a ≤ exponents 0 1 2) :
      a ≤ exponents 0 1 1 := by
    intro i
    fin_cases i
    · exact hb 0
    · exact ha 1
    · exact ha 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      rcases bad_bounds ha with h | h
      · exact span_singleton_le_of_mem (Ideal.subset_span (by simp))
          (Ideal.mem_span_singleton.mpr (monomial_one_dvd_monomial_one.mpr h))
      · exact span_singleton_le_of_mem (Ideal.subset_span (by simp))
          (Ideal.mem_span_singleton.mpr (monomial_one_dvd_monomial_one.mpr h))
    · apply Ideal.span_le.mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨generator_mem bad_one, generator_mem bad_two⟩
  · intro h
    obtain ⟨a, ha, hmin⟩ := (principal_criterion ⟨_, bad_one⟩).mp h
    have hab := hboth a (hmin _ bad_one) (hmin _ bad_two)
    exact (bad_bounds ha).elim (fun h => hleft (h.trans hab)) (fun h => hright (h.trans hab))
  · rw [support_radical]
    exact Ideal.mem_span_singleton_self _
  · rw [hs, monic_mem]
    rintro ⟨a, ha, hab⟩
    exact (bad_bounds ha).elim (fun h => hleft (h.trans hab)) (fun h => hright (h.trans hab))
  · intro i
    apply le_antisymm
    · fin_cases i
      · exact csInf_le' ⟨_, bad_two, rfl⟩
      · exact csInf_le' ⟨_, bad_one, rfl⟩
      · exact csInf_le' ⟨_, bad_one, rfl⟩
    · apply le_csInf (Set.Nonempty.image _ ⟨_, bad_one⟩)
      rintro _ ⟨a, ⟨m, hm, rfl⟩, rfl⟩
      rw [← hs]
      exact support_le_chart badCone m hm i

open AlgebraicGeometry CategoryTheory

private theorem divisorIdeal_is_prime (S k : Type) [AddCommMonoid S] [CommRing k]
    (d : S →+ ℕ) :
    divisorIdeal (k := k) d = RingHom.ker (degreeZeroMap (k := k) d).toRingHom ∧
      (IsDomain (AddMonoidAlgebra k S) → (divisorIdeal (k := k) d).IsPrime) := by
  let f := degreeZeroMap (k := k) d
  have hf (m : S) : f (AddMonoidAlgebra.single m 1) =
      if d m = 0 then AddMonoidAlgebra.single m 1 else 0 := by
    simp [f, degreeZeroMap, AddMonoidAlgebra.lift_single]
  have hmem (x : AddMonoidAlgebra k S) : x - f x ∈ divisorIdeal (k := k) d := by
    induction x using AddMonoidAlgebra.induction_on with
    | of m =>
      change AddMonoidAlgebra.single m 1 - f (AddMonoidAlgebra.single m 1) ∈ _
      rw [hf]
      split_ifs with h
      · simp
      · rw [sub_zero]
        exact Ideal.subset_span ⟨m, Nat.pos_of_ne_zero h, rfl⟩
    | add x y hx hy =>
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy
    | smul r x hx =>
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ r hx
  have hh : divisorIdeal (k := k) d = RingHom.ker f.toRingHom := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨m, hm, rfl⟩
      change f (AddMonoidAlgebra.single m 1) = 0
      rw [hf, if_neg (Nat.ne_of_gt hm)]
    · intro x hx
      change f x = 0 at hx
      simpa only [hx, sub_zero] using hmem x
  refine ⟨hh, ?_⟩
  intro h
  let _ := h
  rw [hh]
  exact RingHom.ker_isPrime _

private theorem characterMap_single {S ι k R : Type} [AddCommMonoid S] [CommRing k]
    [CommRing R] [Algebra k R] (e : S →+ (ι →₀ ℕ)) (u : Multiplicative S →* Rˣ) (m : S) :
    characterMap (k := k) e u (AddMonoidAlgebra.single m 1) =
      monomial (e m) (u (Multiplicative.ofAdd m) : R) := by
  simp [characterMap, AddMonoidAlgebra.lift_single]

private theorem map_divisorIdeal {S ι k R : Type} [AddCommMonoid S] [CommRing k]
    [CommRing R] [Algebra k R] (d : S →+ ℕ) (e : S →+ (ι →₀ ℕ))
    (u : Multiplicative S →* Rˣ) :
    (divisorIdeal (k := k) d).map (characterMap (k := k) e u) =
      monomialIdeal (e '' positiveDegree d) := by
  have hg (m : S) :
      Ideal.span {characterMap (k := k) e u (AddMonoidAlgebra.single m 1)} =
        Ideal.span {monomial (e m) (1 : R)} := by
    rw [characterMap_single, show monomial (e m) (u (Multiplicative.ofAdd m) : R) =
      C (u (Multiplicative.ofAdd m) : R) * monomial (e m) 1 by rw [C_mul_monomial, mul_one]]
    exact Ideal.span_singleton_mul_left_unit ((u (Multiplicative.ofAdd m)).isUnit.map C) _
  simp only [divisorIdeal, Ideal.map_span, monomialIdeal, Set.image_image]
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro _ ⟨m, hm, rfl⟩
    apply (Ideal.span_le.mp ?_) (Set.mem_singleton _)
    rw [hg]
    exact span_singleton_le_of_mem (Ideal.subset_span ⟨m, hm, rfl⟩)
  · rintro _ ⟨m, hm, rfl⟩
    apply (Ideal.span_le.mp ?_) (Set.mem_singleton _)
    rw [← hg]
    exact span_singleton_le_of_mem (Ideal.subset_span ⟨m, hm, rfl⟩)

set_option maxHeartbeats 1000000 in
private theorem comap_affineIdeal {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) :
    (affineIdeal I).comap (Spec.map (CommRingCat.ofHom f)) = affineIdeal (I.map f) := by
  let X := Spec (CommRingCat.of B)
  let Y := Spec (CommRingCat.of A)
  let g : X ⟶ Y := Spec.map (CommRingCat.ofHom f)
  let eX := Scheme.IdealSheafData.equivOfIsAffine (X := X)
  let eY := Scheme.IdealSheafData.equivOfIsAffine (X := Y)
  have htop (J : X.IdealSheafData) : eY (J.map g) = (eX J).comap g.appTop.hom := by
    rw [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    simp [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.Hom.appTop, X, Y, g, eX]
    rfl
  have hmap : (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).map g.appTop.hom =
      (I.map f).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom := by
    simp only [Ideal.map_map]
    congr 1
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop).hom =
      (CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv).hom
    exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm
  apply eq_of_forall_ge_iff
  intro J
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
  change affineIdeal I ≤ J.map g ↔ affineIdeal (I.map f) ≤ J
  rw [← eY.toOrderIso.le_iff_le, ← eX.toOrderIso.le_iff_le]
  change eY (affineIdeal I) ≤ eY (J.map g) ↔ eX (affineIdeal (I.map f)) ≤ eX J
  have hy : eY (affineIdeal I) = I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
    eY.apply_symm_apply _
  have hx : eX (affineIdeal (I.map f)) =
      (I.map f).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom := eX.apply_symm_apply _
  rw [htop, hy, hx, ← Ideal.map_le_iff_le_comap, hmap]

private theorem stalk_formula {ι R : Type} [CommRing R] [IsDomain R]
    {E : Set (ι →₀ ℕ)} (hE : E.Nonempty) (i : ι) :
    rayStalkIdeal (monomialIdeal (R := R) E) i =
      IsLocalRing.maximalIdeal (RayLocal R i) ^ rayOrder E i := by
  classical
  let A := MvPolynomial ι R
  let L := RayLocal R i
  let f : A →+* L := algebraMap A L
  have hp : rayPrime (R := R) i ^ rayOrder E i =
      Ideal.span {X i ^ rayOrder E i} := Ideal.span_singleton_pow _ _
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (rayPrime (R := R) i), ← Ideal.map_pow, hp]
  apply le_antisymm
  · exact Ideal.map_mono ((order_formula hE i (rayOrder E i)).mpr le_rfl)
  · obtain ⟨a, ha, hmin⟩ := Nat.sInf_mem (hE.image (fun a => a i))
    change a i = rayOrder E i at hmin
    have hu : IsUnit (f (monomial (a.erase i) 1)) := by
      apply (IsLocalization.AtPrime.isUnit_to_map_iff L (rayPrime (R := R) i) _).mpr
      intro h
      have hdiv := monomial_one_dvd_monomial_one.mp
        (show monomial (Finsupp.single i 1) (1 : R) ∣ monomial (a.erase i) 1 by
          simpa only [← X_pow_eq_monomial, pow_one] using Ideal.mem_span_singleton.mp h)
      simpa using hdiv i
    have hm : monomial a (1 : R) = monomial (a.erase i) 1 * X i ^ a i := by
      rw [← monomial_add_single, Finsupp.erase_add_single]
    have hmem : f (monomial a 1) ∈ rayStalkIdeal (monomialIdeal E) i :=
      Ideal.mem_map_of_mem f (generator_mem ha)
    rw [hm, map_mul, map_pow, hmin] at hmem
    have hle := span_singleton_le_of_mem hmem
    rw [Ideal.span_singleton_mul_left_unit hu] at hle
    simpa only [rayStalkIdeal, Ideal.map_span, Set.image_singleton, map_pow] using hle

private theorem affineStalk_transport {A : Type} [CommRing A] (I : Ideal A)
    (x : PrimeSpectrum A) :
    (affineStalk (affineIdeal I) x).map (Spec.stalkIso _ x).hom.hom =
      I.map (algebraMap A (Localization.AtPrime x.asIdeal)) := by
  have ht : (affineIdeal I).ideal ⟨⊤, isAffineOpen_top _⟩ =
      I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by simp [affineIdeal]
  simp only [affineStalk, ht, Ideal.map_map]
  congr 1
  change ((Spec.stalkIso (CommRingCat.of A) x).hom.hom).comp
    ((StructureSheaf.toStalk A x).hom) = _
  ext a
  let x' : PrimeSpectrum.Top A := x
  let _ : Algebra A ((structurePresheafInCommRingCat A).stalk x') :=
    (StructureSheaf.toStalk A x').hom.toAlgebra
  exact (StructureSheaf.stalkIso A x').symm.commutes a

private theorem stalk_order {ι R : Type} [CommRing R] [IsDomain R]
    {E : Set (ι →₀ ℕ)} (hE : E.Nonempty) (i : ι) (n : ℕ) :
    rayStalkIdeal (monomialIdeal (R := R) E) i ≤ IsLocalRing.maximalIdeal (RayLocal R i) ^ n ↔
      n ≤ rayOrder E i := by
  let L := RayLocal R i
  let f : MvPolynomial ι R →+* L := algebraMap _ _
  let t := f (X i)
  have hM : IsLocalRing.maximalIdeal L = Ideal.span {t} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (rayPrime (R := R) i)]
    change (Ideal.span {X i}).map f = _
    rw [Ideal.map_span, Set.image_singleton]
  have ht : t ≠ 0 := by
    have hf : Function.Injective f := IsLocalization.injective L
      (rayPrime (R := R) i).primeCompl_le_nonZeroDivisors
    exact fun hz => X_ne_zero i (hf (hz.trans (map_zero f).symm))
  have hnu : ¬ IsUnit t := by
    intro h
    have hh : t ∈ IsLocalRing.maximalIdeal L := hM.symm ▸ Ideal.mem_span_singleton_self _
    exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top (Ideal.eq_top_of_isUnit_mem _ hh h)
  rw [stalk_formula hE, hM, Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_le,
    Set.singleton_subset_iff]
  change t ^ rayOrder E i ∈ (Ideal.span {t ^ n} : Ideal L) ↔ _
  rw [Ideal.mem_span_singleton, pow_dvd_pow_iff ht hnu]

private theorem chart_conclusion (S ι k R : Type) [AddCommMonoid S] [CommRing k]
    [CommRing R] [IsDomain R] [Algebra k R] (d : S →+ ℕ) (e : S →+ (ι →₀ ℕ))
    (u : Multiplicative S →* Rˣ) (h : (positiveDegree d).Nonempty) :
    ChartConclusion S ι k R d e u := by
  dsimp only [ChartConclusion]
  refine ⟨map_divisorIdeal d e u, comap_affineIdeal _ _, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [comap_affineIdeal, affineStalk_transport]
      rfl
    · rw [map_divisorIdeal]
      exact stalk_order (h.image e) i
  · rw [map_divisorIdeal]
    exact principal_criterion (h.image e)

private theorem least_generator {ι R : Type} [CommRing R] [IsDomain R]
    {E : Set (ι →₀ ℕ)} {a : ι →₀ ℕ} (ha : a ∈ E) (h : ∀ b ∈ E, a ≤ b) :
    monomialIdeal (R := R) E = Ideal.span {monomial a 1} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨b, hb, rfl⟩
    exact Ideal.mem_span_singleton.mpr (monomial_one_dvd_monomial_one.mpr (h b hb))
  · exact span_singleton_le_of_mem (generator_mem ha)

private theorem surface_degree_pos {r i : ℕ} (hr : 0 < r) (hi : i ≤ r) (hip : 0 < i)
    (m : surfaceMonoid r) (hm : m ∈ surfacePositive r) : 0 < surfaceDegree r i hi m := by
  have h : 0 < surfaceNumerator r i m.1 :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hip hm) (Nat.le_add_right _ _)
  exact Nat.div_pos (Nat.le_of_dvd h (surfaceIntegralNumerator r i hi m).2) hr

private theorem surface_apply (r i : ℕ) (hi : i < r) (m : surfaceMonoid r) (j : Fin 2) :
    surfaceExponents r i hi m j =
      (![surfaceDegree r i (Nat.le_of_lt hi), surfaceDegree r (i+1) hi] :
        Fin 2 → surfaceMonoid r →+ ℕ) j m := by
  simp [surfaceExponents, smoothExponents]

private theorem surface_least {r i : ℕ} (hr : 2 ≤ r) (hi : i < r) :
    let E := surfaceExponents r i hi '' surfacePositive r
    surfaceSupport i ∈ E ∧ ∀ b ∈ E, surfaceSupport i ≤ b := by
  have hp : 0 < r := by omega
  constructor
  · by_cases h₀ : i = 0
    · subst i
      let m : surfaceMonoid r := ⟨![r, 0], by change r % r = 0 % r; simp⟩
      refine ⟨m, hp, ?_⟩
      ext j
      rw [surface_apply]
      fin_cases j
      · change (0 * r + (r-0) * 0) / r = 0
        simp
      · change (1 * r + (r-1) * 0) / r = 1
        simp [Nat.div_self hp]
    · let m : surfaceMonoid r := ⟨![1, 1], rfl⟩
      have hdeg (a : ℕ) (ha : a ≤ r) : surfaceDegree r a ha m = 1 := by
        change (a * 1 + (r-a) * 1) / r = 1
        simp [Nat.add_sub_of_le ha, Nat.div_self hp]
      refine ⟨m, Nat.one_pos, ?_⟩
      ext j
      rw [surface_apply]
      fin_cases j
      · change surfaceDegree r i (Nat.le_of_lt hi) m = if i = 0 then 0 else 1
        rw [if_neg h₀, hdeg]
      · change surfaceDegree r (i+1) hi m = 1
        exact hdeg _ _
  · rintro _ ⟨m, hm, rfl⟩ j
    rw [surface_apply]
    fin_cases j
    · change (if i = 0 then 0 else 1) ≤ surfaceDegree r i (Nat.le_of_lt hi) m
      split_ifs with h
      · exact Nat.zero_le _
      · exact surface_degree_pos hp (Nat.le_of_lt hi) (Nat.pos_of_ne_zero h) m hm
    · change 1 ≤ surfaceDegree r (i+1) hi m
      exact surface_degree_pos hp hi (Nat.succ_pos i) m hm

private theorem blowup_apply (j : Fin 2) (a : Fin 2 →₀ ℕ) (k : Fin 2) :
    blowupExponents j a k = (![a 0 + a 1, a j] : Fin 2 → ℕ) k := by
  fin_cases k <;> rfl

private theorem blowup_mono (j : Fin 2) : Monotone (blowupExponents j) := by
  intro a b h k
  rw [blowup_apply, blowup_apply]
  fin_cases k
  · exact Nat.add_le_add (h 0) (h 1)
  · exact h j

private theorem axisBlowupMap_monomial (k : Type) [CommRing k] (j : Fin 2)
    (a : Fin 2 →₀ ℕ) : axisBlowupMap k j (monomial a 1) = monomial (blowupExponents j a) 1 := by
  change characterMap (k := k) (R := k) (blowupExponents j) 1 (AddMonoidAlgebra.single a 1) = _
  rw [characterMap_single]
  rfl

private theorem axisBlowupMap_X (k : Type) [CommRing k] (j l : Fin 2) :
    axisBlowupMap k j (X l) = X 0 * (if l = j then X 1 else 1) := by
  classical
  have hX (a : Fin 2) : (X a : MvPolynomial (Fin 2) k) = monomial (Finsupp.single a 1) 1 := by
    simpa only [pow_one] using (show (X a : MvPolynomial (Fin 2) k) ^ 1 = _ from X_pow_eq_monomial)
  rw [hX l, axisBlowupMap_monomial]
  fin_cases j <;> fin_cases l <;> simp [hX, monomial_mul] <;>
    congr 2 <;> ext i <;> fin_cases i <;> simp [blowup_apply, Finsupp.add_apply]

private theorem axisBlowupMap_ideal (k : Type) [CommRing k] (j : Fin 2)
    (E : Set (Fin 2 →₀ ℕ)) :
    (monomialIdeal (R := k) E).map (axisBlowupMap k j) =
      monomialIdeal (blowupExponents j '' E) := by
  simp only [monomialIdeal, Ideal.map_span, Set.image_image, axisBlowupMap_monomial]

private theorem surface_conclusion (k : Type) [Field k] (r : ℕ) (hr : 2 ≤ r) :
    SurfaceConclusion k r := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨m.1 0 / r, m.1 1 / r, m.1 0 % r, Nat.mod_lt _ (by omega), ?_, ?_⟩
    · exact (Nat.mod_add_div (m.1 0) r).symm.trans (Nat.add_comm _ _)
    · have hm : m.1 0 % r = m.1 1 % r := m.2
      rw [hm, Nat.add_comm]
      exact (Nat.mod_add_div (m.1 1) r).symm
  · intro i hi
    obtain ⟨ha, hmin⟩ := surface_least hr hi
    have hs := least_generator (R := k) ha hmin
    refine ⟨?_, hs, ?_, ?_⟩
    · rw [comap_affineIdeal, map_divisorIdeal]
      rfl
    · apply (Ideal.isRadical_iff_quotient_reduced _).mp
      rw [hs]
      apply squarefree_radical
      intro j
      fin_cases j
      · change (if i = 0 then 0 else 1) ≤ 1
        split <;> omega
      · exact le_rfl
    · change (Matrix.det !![(i : ℤ), (i : ℤ) + 1; 1, 1]).natAbs = 1
      rw [Matrix.det_fin_two_of]
      omega
  · intro i
    ext j
    fin_cases j
    · simp [surfaceRay]
      omega
    · simp [surfaceRay]
  · intro i hi hpos j
    let E := (blowupExponents j).comp (surfaceExponents r i hi) '' surfacePositive r
    let a : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 1]
    let b : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1]
    obtain ⟨hs, hmin⟩ := surface_least hr hi
    have hb : surfaceSupport i = b := by
      ext l
      fin_cases l
      · change (if i = 0 then 0 else 1) = 1
        simp [Nat.ne_of_gt hpos]
      · rfl
    have hba : blowupExponents j (surfaceSupport i) = a := by
      rw [hb]
      ext l
      rw [blowup_apply]
      fin_cases l
      · rfl
      · fin_cases j <;> rfl
    have ha : a ∈ E := by
      obtain ⟨m, hm, he⟩ := hs
      exact ⟨m, hm, by simpa only [AddMonoidHom.comp_apply, he] using hba⟩
    have hle (c : Fin 2 →₀ ℕ) (hc : c ∈ E) : a ≤ c := by
      obtain ⟨m, hm, rfl⟩ := hc
      rw [← hba]
      exact blowup_mono j (hmin _ ⟨m, hm, rfl⟩)
    have hI := least_generator (R := k) ha hle
    refine ⟨axisBlowupMap_X k j, ?_, ?_, hI, ?_, ?_⟩
    · rw [comap_affineIdeal, axisBlowupMap_ideal, Set.image_image]
      rfl
    · rw [comap_affineIdeal, map_divisorIdeal]
      rfl
    · have horder : rayOrder E 0 = 2 := by
        apply le_antisymm (csInf_le' (show 2 ∈ (fun c : Fin 2 →₀ ℕ => c 0) '' E from ⟨a, ha, rfl⟩))
        apply le_csInf (Set.Nonempty.image _ ⟨a, ha⟩)
        rintro _ ⟨c, hc, rfl⟩
        exact hle c hc 0
      simpa only [horder] using stalk_formula (R := k) ⟨a, ha⟩ 0
    · intro hrad
      have hh : monomial b (1 : k) ∈ (monomialIdeal E).radical := by
        apply Ideal.mem_radical_iff.mpr
        refine ⟨2, ?_⟩
        rw [monomial_pow, one_pow]
        exact monic_mem.mpr ⟨a, ha, fun l => by fin_cases l <;> decide⟩
      obtain ⟨c, hc, hcb⟩ := (monic_mem (R := k)).mp (hrad hh)
      have hbad := (hle c hc).trans hcb (0 : Fin 2)
      change 2 ≤ 1 at hbad
      omega

private theorem quotient_chart_exponents (c : Cone) :
    quotientExponents c '' positiveDegree (quotientDegree 0) = chartExponents c := by
  have hd (m : quotientMonoid) : quotientDegree 0 m = m.1 0 := by
    simp [quotientDegree, scaledRay, Fin.sum_univ_three]
  have he (m : quotientMonoid) : quotientExponents c m = chartExponent c m.1 := by
    ext j
    simp [quotientExponents, smoothExponents, quotientDegree, chartExponent]
  ext a
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [he]
    exact ⟨m.1, ⟨hd m ▸ hm, m.2⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    let x : quotientMonoid := ⟨m, hm.2⟩
    refine ⟨x, ?_, he x⟩
    change 0 < quotientDegree 0 x
    rw [hd]
    exact hm.1

private theorem ray_le_origin {ι R : Type} [CommRing R] (j : ι) :
    rayPrime (R := R) j ≤ originPrime ι R := by
  apply Ideal.span_le.mpr
  rw [Set.singleton_subset_iff]
  simp [originPrime]

private theorem local_not_principal (k : Type) [Field k] :
    ¬ ((monomialIdeal (R := k) (chartExponents badCone)).map
      (algebraMap _ (Localization.AtPrime (originPrime (Fin 3) k)))).IsPrincipal := by
  classical
  let A := MvPolynomial (Fin 3) k
  let P := originPrime (Fin 3) k
  let L := Localization.AtPrime P
  let f : A →+* L := algebraMap A L
  let u := f (X (0 : Fin 3))
  let v := f (X (1 : Fin 3))
  let w := f (X (2 : Fin 3))
  have hinj : Function.Injective f := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have hu0 : u ≠ 0 := fun h => X_ne_zero (0 : Fin 3) (hinj (by simpa [u] using h))
  have hv0 : v ≠ 0 := fun h => X_ne_zero (1 : Fin 3) (hinj (by simpa [v] using h))
  have hw0 : w ≠ 0 := fun h => X_ne_zero (2 : Fin 3) (hinj (by simpa [w] using h))
  have huprime : Prime u := by
    apply (Ideal.span_singleton_prime hu0).mp
    have h := Ideal.isPrime_map_of_isLocalizationAtPrime P (S := L) (ray_le_origin (R := k) (0 : Fin 3))
    simpa [rayPrime, Ideal.map_span, u, f] using h
  have hnot : ¬ u ∣ w := by
    intro hw
    have hex := Ideal.mem_span_singleton.mpr hw
    have hc := Ideal.under_map_of_isLocalizationAtPrime P (S := L) (ray_le_origin (R := k) (0 : Fin 3))
    have hx : X (2 : Fin 3) ∈ rayPrime (R := k) 0 := by
      rw [← hc]
      simpa [Ideal.under, rayPrime, Ideal.map_span, u, w, f] using hex
    have hd := monomial_one_dvd_monomial_one.mp
      (show monomial (Finsupp.single (0 : Fin 3) 1) (1 : k) ∣
          monomial (Finsupp.single (2 : Fin 3) 1) 1 by
        simpa only [← X_pow_eq_monomial, pow_one] using Ideal.mem_span_singleton.mp hx)
    simpa using hd (0 : Fin 3)
  have hmax (j : Fin 3) : f (X j) ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    exact Ideal.mem_map_of_mem f ((ray_le_origin (R := k) j) (Ideal.mem_span_singleton_self _))
  have hX (j : Fin 3) : (X j : A) = monomial (Finsupp.single j 1) 1 := by
    simpa only [pow_one] using (show (X j : A) ^ 1 = _ from X_pow_eq_monomial)
  have h111 : monomial (exponents 1 1 1) (1 : k) = X 1 * X 2 * X 0 := by
    simp only [hX, monomial_mul, one_mul]
    congr 2
    ext l
    fin_cases l <;> simp [exponent_apply, Finsupp.add_apply]
  have h012 : monomial (exponents 0 1 2) (1 : k) = X 1 * X 2 * X 2 := by
    simp only [hX, monomial_mul, one_mul]
    congr 2
    ext l
    fin_cases l <;> simp [exponent_apply, Finsupp.add_apply]
  rw [(concrete k).1, Ideal.map_span, h111, h012, Set.image_insert_eq, Set.image_singleton]
  simp only [map_mul]
  change ¬ (Ideal.span {v*w*u, v*w*w}).IsPrincipal
  rintro ⟨p, hp⟩
  have hmem : p ∈ Ideal.span ({v*w*u, v*w*w} : Set L) := hp.symm ▸ Ideal.mem_span_singleton_self _
  have hle : Ideal.span ({v*w*u, v*w*w} : Set L) ≤ Ideal.span {v*w} := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨u, rfl⟩, Ideal.mem_span_singleton.mpr ⟨w, rfl⟩⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle hmem)
  have hd (x : L) (hx : v*w*x ∈ ({v*w*u, v*w*w} : Set L)) : q ∣ x := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hp ▸ Ideal.subset_span hx)
    refine ⟨z, mul_left_cancel₀ (mul_ne_zero hv0 hw0) ?_⟩
    simpa only [hq, mul_assoc] using hz
  have hqu := hd u (by simp)
  have hqw := hd w (by simp)
  have hq_unit : IsUnit q := by
    obtain ⟨z, hz⟩ := hqu
    rcases huprime.irreducible.isUnit_or_isUnit hz with h | ⟨z', rfl⟩
    · exact h
    · have hdvd : u ∣ q := ⟨↑z'⁻¹, by rw [hz, mul_assoc]; simp⟩
      exact (hnot (hdvd.trans hqw)).elim
  have hgen : v*w ∈ Ideal.span ({v*w*u, v*w*w} : Set L) := by
    rw [hp, hq]
    change v*w ∈ (Ideal.span {v*w*q} : Ideal L)
    rw [Ideal.span_singleton_mul_right_unit hq_unit]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hgen
  have hone : (1 : L) = s*u + t*w := by
    apply mul_left_cancel₀ (mul_ne_zero hv0 hw0)
    rw [mul_one, mul_add]
    calc
      v*w = s*(v*w*u) + t*(v*w*w) := hst.symm
      _ = v*w*(s*u) + v*w*(t*w) := by ring
  exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top (Ideal.eq_top_of_isUnit_mem _
    (hone ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmax 0)) (Ideal.mul_mem_left _ _ (hmax 2))) isUnit_one)

private theorem quotient_conclusion (k : Type) [Field k] : QuotientConclusion k := by
  refine ⟨?_, local_not_principal k⟩
  intro c
  rw [comap_affineIdeal, map_divisorIdeal, quotient_chart_exponents]

theorem OMA.solution : type_of% @OMA.S_mo_446138.main := by
  refine ⟨divisorIdeal_is_prime, ?_, chart_conclusion, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, support_radical, concrete⟩
  · intro M N ι k R _ _ _ _ _ _ _ pairing rays v hv w hw u d e h
    exact chart_conclusion _ ι k R d e u h
  · intro k _ r hr
    exact surface_conclusion k r hr
  · exact quotient_conclusion
  · intro ι R _ _ E hE
    exact ⟨order_formula hE, principal_criterion hE⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro c hc
    have hfan : resolutionCones =
        [![3, 1, 2], ![4, 3, 2], ![6, 1, 3], ![4, 6, 3],
          ![4, 1, 6], ![5, 4, 2], ![0, 4, 5], ![0, 1, 4]] := by decide
    rw [hfan] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact ⟨![4, 3, 2], by decide, by decide⟩
