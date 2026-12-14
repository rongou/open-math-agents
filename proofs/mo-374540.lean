import OMAStatements.S_mo_374540

/- Crux: for every universe u, every prime natural p, every n : ℕ, every prime ideal I of
Series p n with Series p n ⧸ I flat over PadicInt p, and every nonzero
a : Series p n ⧸ I, there is a field K : Type u with a finite-dimensional Padic p-algebra structure, a
PadicInt p-algebra structure and the compatible scalar tower, and a local
PadicInt p-algebra map f : (Series p n ⧸ I) →ₐ[PadicInt p] Integers p K
such that f a ≠ 0. -/

open OMA.S_mo_374540

universe u

open scoped MvPowerSeries.WithPiTopology nonZeroDivisors

-- A prime maximal among those avoiding s leaves a quotient of dimension at most one.
private theorem oneDimensionalQuotient {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] (s : A) (hs : s ≠ 0) :
    ∃ P : Ideal A, P.IsPrime ∧ s ∉ P ∧
      ∀ Q : Ideal (A ⧸ P), Q.IsPrime → Q ≠ ⊥ → Q.IsMaximal := by
  classical
  obtain ⟨P, hP, hmax⟩ := (set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A)) {P : Ideal A | P.IsPrime ∧ s ∉ P}
      ⟨⊥, Ideal.isPrime_bot, by simpa using hs⟩
  change Ideal A at P
  have hP' : P.IsPrime ∧ s ∉ P := hP
  letI : P.IsPrime := hP'.1
  refine ⟨P, hP'.1, hP'.2, ?_⟩
  let B := A ⧸ P
  let q : A →+* B := Ideal.Quotient.mk P
  letI : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let m := IsLocalRing.maximalIdeal B
  have hnonzero : q s ≠ 0 := fun h => hP'.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hall : ∀ Q : Ideal B, Q.IsPrime → Q ≠ ⊥ → q s ∈ Q := by
    intro Q hQ hQ0
    by_contra hsQ
    have hcom : P ≤ Q.comap q := by
      intro b hb
      change q b ∈ Q
      rw [show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      exact Q.zero_mem
    have hlt : P < Q.comap q := by
      refine lt_of_le_of_ne hcom (fun he => hQ0 ?_)
      calc
        Q = (Q.comap q).map q :=
          (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective Q).symm
        _ = P.map q := congrArg (Ideal.map q) he.symm
        _ = ⊥ := by
          rw [Ideal.map_eq_bot_iff_le_ker]
          exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact hmax (Q.comap q) ⟨Ideal.comap_isPrime q Q, hsQ⟩ hlt
  intro Q hQ hQ0
  suffices Q = m by rw [this]; infer_instance
  by_contra hQm
  -- Prime avoidance gives a principal ideal whose minimal primes avoid the minimal primes of (s).
  let S := Ideal.span ({q s} : Set B)
  have hnot : ∀ T ∈ S.minimalPrimes, ¬ m ≤ T := by
    intro T hT hmT
    have hTm : T ≤ m := IsLocalRing.le_maximalIdeal hT.isPrime.ne_top
    have hm : T = m := le_antisymm hTm hmT
    have hQm' : Q ≤ T := hm ▸ IsLocalRing.le_maximalIdeal hQ.ne_top
    exact hQm ((le_antisymm hQm' (hT.2 ⟨hQ,
      (Ideal.span_singleton_le_iff_mem Q).mpr (hall Q hQ hQ0)⟩ hQm')).trans hm)
  have hav : ¬ (m : Set B) ⊆ ⋃ T ∈ S.minimalPrimes, (T : Set B) := by
    intro H
    obtain ⟨T, hT, hle⟩ := (Ideal.subset_union_prime_finite
      S.finite_minimalPrimes_of_isNoetherianRing (f := id) ⊥ ⊥
      (fun T hT _ _ => hT.isPrime)).mp H
    exact hnot T hT hle
  change ¬ ∀ x ∈ (m : Set B), x ∈ ⋃ T ∈ S.minimalPrimes, (T : Set B) at hav
  push Not at hav
  obtain ⟨x, hxm, hx⟩ := hav
  have hx0 : x ≠ 0 := by
    intro h
    have hproper : S ≠ ⊤ := by
      exact ne_top_of_le_ne_top hQ.ne_top
        ((Ideal.span_singleton_le_iff_mem Q).mpr (hall Q hQ hQ0))
    obtain ⟨T, hT⟩ := S.nonempty_minimalPrimes hproper
    exact hx (Set.mem_iUnion₂.mpr ⟨T, hT, h ▸ T.zero_mem⟩)
  obtain ⟨U, hU, hUm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem m).mpr hxm)
  have hU0 : U ≠ ⊥ := fun h => hx0 (Ideal.mem_bot.mp
    (h ▸ hU.le (Ideal.mem_span_singleton_self x)))
  letI : U.IsPrime := hU.isPrime
  obtain ⟨T, hT, hTU⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem U).mpr (hall U hU.isPrime hU0))
  letI : T.IsPrime := hT.isPrime
  have hT0 : T ≠ ⊥ := fun h => hnonzero (Ideal.mem_bot.mp
    (h ▸ hT.le (Ideal.mem_span_singleton_self (q s))))
  have hT1 : 1 ≤ T.height := by
    simpa only [Ideal.height_bot, zero_add] using
      (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hT0))
  have hU1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hU
  have hEq : T = U := by
    refine eq_of_le_of_not_lt hTU (fun hlt => ?_)
    have h2 : (1 : ℕ∞) + 1 ≤ 1 :=
      (add_le_add_left hT1 1).trans ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hU1)
    norm_num at h2
  exact hx (Set.mem_iUnion₂.mpr ⟨T, hT, hEq ▸ hU.le (Ideal.mem_span_singleton_self x)⟩)

-- The span of lifted generators is compact and approximates every element modulo all powers.
private theorem finiteOfFiniteReduction {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [TopologicalSpace R] [CompactSpace R] [TopologicalSpace B]
    [IsTopologicalRing B] [CompactSpace B] [T2Space B] [ContinuousSMul R B]
    [IsLocalRing B] [IsNoetherianRing B] (r : R)
    (hproper : Ideal.span {algebraMap R B r} ≠ ⊤)
    [Module.Finite R (B ⧸ Ideal.span {algebraMap R B r})] :
    Module.Finite R B := by
  classical
  let t := algebraMap R B r
  let J : Ideal B := Ideal.span {t}
  let q := Ideal.Quotient.mkₐ R J
  obtain ⟨d, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := B ⧸ J)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (b i)
  let N := Submodule.span R (Set.range a)
  have hN : N.FG := Submodule.fg_span (Set.finite_range _)
  have hclosed : IsClosed (N : Set B) := (Submodule.isCompact_of_fg hN).isClosed
  have hfirst (y : B) : ∃ z ∈ N, ∃ w : B, y = z + t * w := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show q y ∈ Submodule.span R (Set.range b) by rw [hb]; trivial)
    let z : B := ∑ i, c i • a i
    have hz : z ∈ N := (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨c, rfl⟩
    have hq : q z = q y := by
      simpa only [z, map_sum, map_smul, show ∀ i, q (a i) = b i from ha] using hc
    have hmem : y - z ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (y-z) = 0
      rw [map_sub, hq, sub_self])
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨z, hz, w, by rw [← hw]; abel⟩
  have happrox (x : B) (n : ℕ) : ∃ z ∈ N, ∃ w : B, x = z + t^n * w := by
    induction n with
    | zero => exact ⟨0, N.zero_mem, x, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz, w, hw⟩ := ih
      obtain ⟨z', hz', w', hw'⟩ := hfirst w
      refine ⟨z + r^n • z', N.add_mem hz (N.smul_mem _ hz'), w', ?_⟩
      rw [hw, hw', Algebra.smul_def, map_pow, pow_succ]
      change z + t^n * (z' + t * w') = z + t^n * z' + t^n * t * w'
      ring
  refine Module.finite_def.mpr ?_
  suffices N = ⊤ by rwa [← this]
  refine eq_top_iff.mpr fun x _ => ?_
  let S (n : ℕ) : Set B := {z | z ∈ N ∧ x - z ∈ J^n}
  have hS (n : ℕ) : IsClosed (S n) :=
    hclosed.inter ((IsNoetherianRing.isClosed_ideal (J^n)).preimage
      (continuous_const.sub continuous_id))
  have hSne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨z, hz, w, hw⟩ := happrox x n
    refine ⟨z, hz, ?_⟩
    rw [hw, add_sub_cancel_left]
    change t^n * w ∈ (Ideal.span {t})^n
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr ⟨w, rfl⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n z hz => ⟨hz.1, Ideal.pow_le_pow_right (Nat.le_succ _) hz.2⟩)
    hSne (hS 0).isCompact hS
  have hz' : x - z ∈ ⨅ n : ℕ, J^n :=
    (Submodule.mem_iInf _).mpr fun n => (Set.mem_iInter.mp hz n).2
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing J hproper, Submodule.mem_bot, sub_eq_zero] at hz'
  rw [hz']
  exact (Set.mem_iInter.mp hz 0).1

-- Quotienting by the nonzero parameter gives a compact Artinian ring, hence a finite ring.
private theorem finiteOfOneDimensional {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [TopologicalSpace R] [CompactSpace R] [TopologicalSpace B]
    [IsTopologicalRing B] [CompactSpace B] [T2Space B] [ContinuousSMul R B]
    [IsLocalRing B] [IsNoetherianRing B] (r : R)
    (hproper : Ideal.span {algebraMap R B r} ≠ ⊤) (hr : algebraMap R B r ≠ 0)
    (hmax : ∀ Q : Ideal B, Q.IsPrime → Q ≠ ⊥ → Q.IsMaximal) :
    Module.Finite R B := by
  let J : Ideal B := Ideal.span {algebraMap R B r}
  let q := Ideal.Quotient.mk J
  haveI : T1Space (B ⧸ J) := QuotientAddGroup.t1Space_iff.mpr
    (IsNoetherianRing.isClosed_ideal J)
  haveI : Ring.KrullDimLE 0 (B ⧸ J) := Ring.krullDimLE_zero_iff.mpr fun Q hQ => by
    have hQ' : (Ideal.comap q Q).IsMaximal := hmax _ (Ideal.comap_isPrime _ _)
      (fun h => hr (Ideal.mem_bot.mp (h ▸ show algebraMap R B r ∈ Ideal.comap q Q from by
        change q (algebraMap R B r) ∈ Q
        rw [show q (algebraMap R B r) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
        exact Q.zero_mem)))
    have hm := Ideal.map_eq_top_or_isMaximal_of_surjective q
      Ideal.Quotient.mk_surjective hQ'
    rw [Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective] at hm
    exact hm.resolve_left hQ.ne_top
  haveI : IsArtinianRing (B ⧸ J) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  haveI : Finite (B ⧸ J) := IsArtinianRing.finite_of_compactSpace_of_t2Space
  exact finiteOfFiniteReduction r hproper

private theorem finiteExtensionPoint (p : ℕ) [Fact p.Prime] {D : Type}
    [CommRing D] [IsDomain D] [IsLocalRing D] [Algebra (PadicInt p) D]
    [Module.Finite (PadicInt p) D]
    (hp0 : algebraMap (PadicInt p) D (p : PadicInt p) ≠ 0)
    (hpm : algebraMap (PadicInt p) D (p : PadicInt p) ∈ IsLocalRing.maximalIdeal D)
    (hmax : ∀ Q : Ideal D, Q.IsPrime → Q ≠ ⊥ → Q.IsMaximal)
    (H : ∀ (K : Type u) [Field K] [Algebra (Padic p) K] [FiniteDimensional (Padic p) K]
      [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K],
      ∀ (f : D →ₐ[PadicInt p] Integers p K), IsLocalHom f → Function.Injective f → False) :
    False := by
  let R := PadicInt p
  let r : R := p
  have hr : r ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have inj : Function.Injective (algebraMap R D) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra h
    obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p h
    have hn' : r^n ∈ RingHom.ker (algebraMap R D) :=
      hn ▸ Ideal.mem_span_singleton_self _
    have hz : algebraMap R D (r^n) = 0 := hn'
    rw [map_pow] at hz
    exact (pow_ne_zero n hp0) hz
  let K₀ := FractionRing D
  have injK : Function.Injective (algebraMap R K₀) := by
    rw [IsScalarTower.algebraMap_eq R D K₀]
    exact (IsFractionRing.injective D K₀).comp inj
  let l : Padic p →+* K₀ := IsFractionRing.lift injK
  letI : Algebra (Padic p) K₀ := l.toAlgebra
  letI : IsScalarTower R (Padic p) K₀ := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap injK x).symm)
  let M := Algebra.algebraMapSubmonoid D (nonZeroDivisors R)
  -- Every nonzero element of D divides a power of p, so inverting the base suffices.
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hx) (inj (h.trans (map_zero _).symm)))
  haveI : IsLocalization M K₀ := (IsLocalization.iff_of_le_of_exists_dvd (S := K₀) M _ hM (by
    intro x hx
    have hx0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
    let J : Ideal D := Ideal.span {x}
    have ht : algebraMap R D r ∈ J.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.mpr fun Q hQ => ?_
      have hQ0 : Q ≠ ⊥ := fun h => hx0
        (Ideal.mem_bot.mp (h ▸ hQ.1 (Ideal.mem_span_singleton_self x)))
      rwa [IsLocalRing.eq_maximalIdeal (hmax Q hQ.2 hQ0)]
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ht
    refine ⟨algebraMap R D (r^n), ⟨r^n, mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero _ hr), rfl⟩, ?_⟩
    rw [map_pow]
    exact Ideal.mem_span_singleton.mp hn)).mpr inferInstance
  haveI : FiniteDimensional (Padic p) K₀ :=
    Module.Finite.of_isLocalization R D (nonZeroDivisors R)
  let K := ULift.{u} K₀
  haveI : FiniteDimensional (Padic p) K :=
    Module.Finite.equiv (ULift.algEquiv (R := Padic p) (A := K₀)).symm.toLinearEquiv
  let e : D →ₐ[R] K := (ULift.algEquiv (R := R) (A := K₀)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom R D K₀)
  have he : Function.Injective e :=
    (ULift.algEquiv (R := R) (A := K₀)).symm.injective.comp (IsFractionRing.injective D K₀)
  let f : D →ₐ[R] Integers p K := e.codRestrict _ fun x =>
    (IsIntegral.of_finite R x).map e
  have hf : Function.Injective f := fun x y h => he (congrArg Subtype.val h)
  have hfi : f.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap R D) f.toRingHom
    have hfcomp : f.toRingHom.comp (algebraMap R D) = algebraMap R (Integers p K) :=
      f.comp_algebraMap
    rw [hfcomp]
    exact Algebra.IsIntegral.isIntegral
  exact H K f ⟨(hfi.isLocalHom hf).map_nonunit⟩ hf

private theorem separates (p n : ℕ) [Fact p.Prime]
    (I : Ideal (Series p n)) [I.IsPrime]
    [Module.Flat (PadicInt p) (Series p n ⧸ I)]
    (a : Series p n ⧸ I) (ha : a ≠ 0)
    (H : ∀ (K : Type u) [Field K] [Algebra (Padic p) K] [FiniteDimensional (Padic p) K]
      [Algebra (PadicInt p) K] [IsScalarTower (PadicInt p) (Padic p) K],
      ∀ (f : (Series p n ⧸ I) →ₐ[PadicInt p] Integers p K), IsLocalHom f → f a = 0) :
    False := by
  let R := PadicInt p
  let S := Series p n
  let A := S ⧸ I
  let r : R := p
  let q₀ := Ideal.Quotient.mkₐ R I
  letI : IsLocalRing A := IsLocalRing.of_surjective' q₀.toRingHom Ideal.Quotient.mk_surjective
  have hr : r ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpa : algebraMap R A r * a ≠ 0 := by
    rw [← Algebra.smul_def]
    exact smul_ne_zero hr ha
  obtain ⟨P, hP, havoid, hmax⟩ := oneDimensionalQuotient _ hpa
  letI : P.IsPrime := hP
  let D := A ⧸ P
  let q := Ideal.Quotient.mkₐ R P
  letI : IsLocalRing D := IsLocalRing.of_surjective' q.toRingHom Ideal.Quotient.mk_surjective
  have hn : q (algebraMap R A r) * q a ≠ 0 := by
    rw [← map_mul]
    exact fun h => havoid (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hp0 : algebraMap R D r ≠ 0 := by
    intro h
    exact hn (by rw [q.commutes, h, zero_mul])
  have ha0 : q a ≠ 0 := by
    intro h
    exact hn (by rw [h, mul_zero])
  have hnonunit : ¬ IsUnit (algebraMap R S r) := fun h => by
    apply PadicInt.p_nonunit (p := p)
    have hc := MvPowerSeries.isUnit_iff_constantCoeff.mp h
    change IsUnit (MvPowerSeries.constantCoeff (MvPowerSeries.C r : S)) at hc
    simpa only [MvPowerSeries.constantCoeff_C] using hc
  have hlocal₀ := IsLocalHom.of_surjective q₀.toRingHom Ideal.Quotient.mk_surjective
  have hlocal := IsLocalHom.of_surjective q.toRingHom Ideal.Quotient.mk_surjective
  have hpm : algebraMap R D r ∈ IsLocalRing.maximalIdeal D := by
    change ¬ IsUnit (algebraMap R D r)
    intro hu
    apply hnonunit
    apply hlocal₀.map_nonunit
    apply hlocal.map_nonunit
    change IsUnit (q (q₀ (algebraMap R S r)))
    rwa [q₀.commutes, q.commutes]
  have hproper : Ideal.span {algebraMap R D r} ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal D).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hpm)
  letI : CompactSpace S := inferInstanceAs (CompactSpace (((Fin n) →₀ ℕ) → R))
  letI : T1Space A := QuotientAddGroup.t1Space_iff.mpr (IsNoetherianRing.isClosed_ideal I)
  letI : T1Space D := QuotientAddGroup.t1Space_iff.mpr (IsNoetherianRing.isClosed_ideal P)
  have hc : Continuous (algebraMap R D) := by
    have hc₀ : Continuous (algebraMap R S) := MvPowerSeries.WithPiTopology.continuous_C
    have hq₀ : Continuous q₀ := QuotientAddGroup.continuous_mk
    have hq : Continuous q := QuotientAddGroup.continuous_mk
    have hfun : (fun x : R => q (q₀ (algebraMap R S x))) = (algebraMap R D : R → D) :=
      funext fun x => (congrArg q (q₀.commutes x)).trans (q.commutes x)
    rw [← hfun]
    exact hq.comp (hq₀.comp hc₀)
  letI : ContinuousSMul R D := ⟨by
    simp only [Algebra.smul_def]
    exact (hc.comp continuous_fst).mul continuous_snd⟩
  letI : Module.Finite R D := finiteOfOneDimensional r hproper hp0 hmax
  refine finiteExtensionPoint p hp0 hpm hmax ?_
  intro K hK hAlg hFin hBase hTower f hf hinj
  have hcomp : IsLocalHom (f.comp q) :=
    ⟨fun x hx => hlocal.map_nonunit x (hf.map_nonunit _ hx)⟩
  exact ha0 (hinj (by simpa only [AlgHom.comp_apply, map_zero] using H K (f.comp q) hcomp))

theorem OMA.solution : type_of% @OMA.S_mo_374540.main := by
  intro p n k hp _ I hI hflat H
  let J := coordinateIdeal p n k
  let q := Ideal.Quotient.mkₐ (PadicInt p) I
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (MvPowerSeries.X i.val) = 0
    by_contra hne
    refine separates p n I _ hne ?_
    intro K hK hAlg hFin hBase hTower f hf
    obtain ⟨g, _, hg⟩ := H K f hf
    have hh := congrArg (fun h : Series p n →ₐ[PadicInt p] Integers p K =>
      h (MvPowerSeries.X i.val)) hg
    change g (Ideal.Quotient.mk J (MvPowerSeries.X i.val)) =
      f (q (MvPowerSeries.X i.val)) at hh
    have hz : Ideal.Quotient.mk J (MvPowerSeries.X i.val) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩ : _ ∈ J)
    rw [hz, map_zero] at hh
    exact hh.symm
  let g := Ideal.Quotient.liftₐ J q (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hJI hx))
  refine ⟨g, ?_, ?_⟩
  · letI : Nontrivial (Series p n ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hI.ne_top hJI)
    letI : IsLocalRing (Series p n ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hs : Function.Surjective g.toRingHom := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk J x, rfl⟩
    exact ⟨(IsLocalHom.of_surjective g.toRingHom hs).map_nonunit⟩
  · ext x
    rfl
