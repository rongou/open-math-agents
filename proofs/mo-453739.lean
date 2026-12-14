import OMAStatements.S_mo_453739

/-
Crux (determinant comparison on overlaps). For every commutative ring R, every
n : ℕ, and every exact sequence 0 → E[n-1] → ⋯ → E[0] → F → 0 of R-modules,
write K[0] = F, K[n] = 0, and K[j+1] = ker(E[j] → K[j]) for every j < n.
For every choice of finite ranks of these modules, every reindexing of each
sum of the two adjacent cycle bases into the fixed term index set, and every
two systems of bases of all K[j] and of splittings of all E[j] → K[j], let
a[j] be the change-of-basis determinant on K[j] and let d[j] be the
change-of-basis determinant on E[j] in the induced split bases.
Then a[0] = ∏ j < n, d[j] raised to (-1)^j. For every overlap of two affine
charts with such compatible bases of sections, the induced determinant
frames therefore give the same R-linear comparison over the overlap.
-/

namespace OMA
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u v

private theorem principal_of_fraction {R : Type u} {K : Type v}
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] (z : K)
    (hz : z ∉ Set.range (algebraMap R K))
    (h : ∀ a ∈ IsLocalRing.maximalIdeal R, z * algebraMap R K a ∈ Set.range (algebraMap R K)) :
    IsPrincipalIdealRing R := by
  classical
  let I := IsLocalRing.maximalIdeal R
  let N := Submodule.map (Algebra.linearMap R K) I
  have hI : I ≠ ⊥ := by
    intro hi
    have hf : IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.2 hi
    exact hz ((IsFractionRing.surjective_iff_isField (K := K)).2 hf z)
  have hN : N ≠ ⊥ := by
    intro hn
    obtain ⟨a, ha, hane⟩ := (Submodule.ne_bot_iff _).mp hI
    have ha' : algebraMap R K a ∈ N := ⟨a, ha, rfl⟩
    exact hane ((IsFractionRing.to_map_eq_zero_iff (K := K)).1
      ((Submodule.mem_bot R).1 (hn ▸ ha')))
  have hex : ∃ a ∈ I, ∃ b : R, IsUnit b ∧ algebraMap R K b = z * algebraMap R K a := by
    by_contra! hn
    have hstable : ∀ w ∈ N, z • w ∈ N := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb⟩ := h a ha
      exact ⟨b, (IsLocalRing.mem_maximalIdeal b).2 (fun hu => hn a ha b hu hb), hb⟩
    exact hz (IsIntegrallyClosed.algebraMap_eq_of_integral
      (isIntegral_of_smul_mem_submodule N hN ((IsNoetherian.noetherian I).map _) z hstable))
  obtain ⟨a, ha, b, hb, he⟩ := hex
  have hbp : algebraMap R K b ≠ 0 := (hb.map (algebraMap R K)).ne_zero
  have hz0 : z ≠ 0 := fun hh => hbp (by simp [he, hh])
  have hp : I.IsPrincipal := by
    refine ⟨⟨a, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 ha)⟩⟩
    intro c hc
    obtain ⟨d, hd⟩ := h c hc
    obtain ⟨e, he'⟩ := (hb.dvd : b ∣ d)
    refine Ideal.mem_span_singleton'.2 ⟨e, ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul]
    apply mul_left_cancel₀ hz0
    calc
      z * (algebraMap R K e * algebraMap R K a) =
          algebraMap R K b * algebraMap R K e := by rw [he]; ring
      _ = z * algebraMap R K c := by rw [← map_mul, ← he', hd]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 4 0).1 hp

private def denominatorIdeal {R : Type u} {K : Type v}
    [CommRing R] [Field K] [Algebra R K] (z : K) : Ideal R :=
  (Algebra.linearMap R K).range.colon {z}

private theorem mem_denominatorIdeal {R : Type u} {K : Type v}
    [CommRing R] [Field K] [Algebra R K] {z : K} {a : R} :
    a ∈ denominatorIdeal z ↔ ∃ b : R, algebraMap R K b = z * algebraMap R K a := by
  rw [denominatorIdeal, Submodule.mem_colon_singleton]
  change (∃ b : R, algebraMap R K b = a • z) ↔ _
  rw [Algebra.smul_def, mul_comm]

private theorem mem_localization_iff_denominator {R : Type u} {K : Type v}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Submonoid R) (hS : S ≤ R⁰) (z : K) :
    z ∈ Localization.subalgebra K S hS ↔ ∃ a ∈ S, a ∈ denominatorIdeal z := by
  change (∃ b a : R, ∃ ha : a ∈ S, z = IsLocalization.mk' K b ⟨a, hS ha⟩) ↔ _
  constructor
  · rintro ⟨b, a, ha, rfl⟩
    exact ⟨a, ha, mem_denominatorIdeal.2 ⟨b, (IsLocalization.mk'_spec K b ⟨a, hS ha⟩).symm⟩⟩
  · rintro ⟨a, ha, hz⟩
    obtain ⟨b, hb⟩ := mem_denominatorIdeal.1 hz
    exact ⟨b, a, ha, (IsLocalization.eq_mk'_iff_mul_eq (M := R⁰)).2 hb.symm⟩

private theorem normal_domain_denominator {R : Type u} {K : Type v}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] (x : K)
    (hx : x ∉ Set.range (algebraMap R K)) :
    ∃ p : PrimeSpectrum R,
      IsPrincipalIdealRing (Localization.AtPrime p.asIdeal) ∧
      x ∉ Localization.subalgebra K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors := by
  classical
  let N := (Algebra.linearMap R K).range
  let q := N.mkQ
  have hq (z : K) : q z = 0 ↔ z ∈ Set.range (algebraMap R K) :=
    Submodule.Quotient.mk_eq_zero N
  have hcolon (z : K) : (⊥ : Submodule R (K ⧸ N)).colon {q z} = denominatorIdeal z := by
    ext a
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, hq,
      denominatorIdeal, Submodule.mem_colon_singleton]
    rfl
  obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (q x)
    (fun h => hx ((hq x).mp h))
  obtain ⟨hprime, w, hw⟩ := isAssociatedPrime_iff.mp hp
  letI := hprime
  obtain ⟨y, rfl⟩ := N.mkQ_surjective w
  rw [hcolon] at hw hle
  let S := Localization.subalgebra K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hy : y ∉ S := by
    intro hy
    obtain ⟨a, ha, ha'⟩ := (mem_localization_iff_denominator _ _ _).1 hy
    exact ha (hw ▸ ha')
  have hxs : x ∉ S := by
    intro hx
    obtain ⟨a, ha, ha'⟩ := (mem_localization_iff_denominator _ _ _).1 hx
    exact ha (hle ha')
  letI : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing p.primeCompl S inferInstance
  letI : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S
    p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hS : IsPrincipalIdealRing S := by
    apply principal_of_fraction y (fun ⟨a, ha⟩ => hy (ha ▸ a.property))
    intro a ha
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj p.primeCompl a
    have hbp : b ∈ p := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal S p, Ideal.mem_under, ← ht]
      exact Ideal.mul_mem_right _ _ ha
    obtain ⟨c, hc⟩ := mem_denominatorIdeal.1 (hw ▸ hbp)
    refine ⟨IsLocalization.mk' S c t, ?_⟩
    change ((IsLocalization.mk' S c t : S) : K) = y * (a : K)
    have ht0 : algebraMap R K (t : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (p.primeCompl_le_nonZeroDivisors t.2)
    apply mul_right_cancel₀ ht0
    have he₁ := congrArg (fun v : S => (v : K)) (IsLocalization.mk'_spec S c t)
    have he₂ := congrArg (fun v : S => (v : K)) ht
    change ((IsLocalization.mk' S c t : S) : K) * algebraMap R K (t : R) = algebraMap R K c at he₁
    change (a : K) * algebraMap R K (t : R) = algebraMap R K b at he₂
    rw [he₁, mul_assoc, he₂, hc]
  refine ⟨⟨p, hprime⟩, ?_, hxs⟩
  exact IsPrincipalIdealRing.of_surjective
    (IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).toRingHom
    (IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).surjective

open scoped TensorProduct

private theorem integrallyClosed_of_etale {R : Type u} {A : Type v}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra.Etale R A] :
    IsIntegrallyClosed A := by
  let K := FractionRing R
  let B := A ⊗[R] K
  let S := Algebra.algebraMapSubmonoid A R⁰
  have hS : S ≤ A⁰ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ le_rfl
  have hloc : IsLocalization S B := IsLocalization.tensor K _
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hS
  letI : Algebra K B := Algebra.TensorProduct.rightAlgebra
  letI : Algebra.Etale K B :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight R K A)
  letI : Module.Finite K B := Algebra.FormallyUnramified.finite_of_free K B
  have hf : IsField B := isField_of_isIntegral_of_isField' (Field.toIsField K)
  have hfraction : IsFractionRing A B := IsLocalization.of_le S A⁰ hS (fun a ha => by
    letI : Field B := hf.toField
    exact isUnit_iff_ne_zero.mpr (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors B hS ha))
  refine (isIntegrallyClosed_iff B).2 (fun {x} hx => ?_)
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := A) (B := K)).2 ⟨x, hx⟩
  have he : (TensorProduct.toIntegralClosure R A K t : B) = x := congrArg Subtype.val ht
  rw [← he]
  clear he ht hx x
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨a₁, ha₁⟩ := h₁
    obtain ⟨a₂, ha₂⟩ := h₂
    exact ⟨a₁ + a₂, by simp [ha₁, ha₂]⟩
  | tmul a z =>
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral z.property
    refine ⟨c • a, ?_⟩
    change (c • a) ⊗ₜ[R] (1 : K) = a ⊗ₜ[R] (z : K)
    rw [← hc, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]

private theorem integrallyClosed_of_smooth {k : Type u} {A : Type v}
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.Smooth k A] :
    IsIntegrallyClosed A := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  obtain ⟨f, hfp, d, halg, hst, hstd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have hf : f ≠ 0 := fun h => hfp (h.symm ▸ p.zero_mem)
  letI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hf))
  have hc : IsIntegrallyClosed (Localization.Away f) :=
    integrallyClosed_of_etale (R := MvPolynomial (Fin d) k)
  let g : Localization.Away f →+* Localization.AtPrime p :=
    IsLocalization.Away.lift f (IsLocalization.map_units _ (⟨f, hfp⟩ : p.primeCompl))
  letI : Algebra (Localization.Away f) (Localization.AtPrime p) := g.toAlgebra
  letI : IsScalarTower A (Localization.Away f) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq' (by
      change algebraMap A (Localization.AtPrime p) = g.comp (algebraMap A (Localization.Away f))
      exact (IsLocalization.lift_comp _).symm)
  have hinj : Function.Injective (algebraMap A (Localization.Away f)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hf))
  let T := Algebra.algebraMapSubmonoid (Localization.Away f) p.primeCompl
  have hT : T ≤ (Localization.Away f)⁰ :=
    map_le_nonZeroDivisors_of_injective _ hinj p.primeCompl_le_nonZeroDivisors
  have : IsLocalization T (Localization.AtPrime p) := by
    have hu : Algebra.algebraMapSubmonoid (Localization.AtPrime p) (Submonoid.powers f) ≤
        IsUnit.submonoid (Localization.AtPrime p) := by
      rw [Algebra.algebraMapSubmonoid, Submonoid.map_le_iff_le_comap, Submonoid.powers_le]
      exact (IsLocalization.map_units _ (⟨f, hfp⟩ : p.primeCompl))
    have := IsLocalization.of_le_isUnit hu
    exact IsLocalization.commutes (Localization.Away f) (Localization.AtPrime p)
      (Localization.AtPrime p) (Submonoid.powers f) p.primeCompl
  exact isIntegrallyClosed_of_isLocalization _ T hT


private theorem smooth_affine_integrallyClosed {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    IsIntegrallyClosed Γ(X, V) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let f := p.appLE ⊤ V (by simp)
  have h : f.hom.Smooth := p.smooth_appLE (isAffineOpen_top _) hV (by simp)
  have hs : (e ≫ f).hom.Smooth := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Smooth.propertyIsLocal.respectsIso.cancel_left_isIso e f).2 h
  letI : Algebra k Γ(X, V) := (e ≫ f).hom.toAlgebra
  letI : Algebra.Smooth k Γ(X, V) := RingHom.smooth_algebraMap.mp hs
  exact integrallyClosed_of_smooth (k := k)

private theorem generic_mem_of_nonempty {X : Scheme.{u}} [IsIntegral X]
    (W : X.Opens) [Nonempty W] : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)

private theorem integral_restr_to_open_injective {X : Scheme.{u}} [IsIntegral X]
    (U V : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Injective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  by_cases hn : Nonempty V
  · have hD : Nonempty ↥((V ⊓ U : X.Opens) : Set X) := ⟨⟨genericPoint X, generic_mem_of_nonempty V, hU⟩⟩
    exact @map_injective_of_isIntegral X _ (V ⊓ U) V (homOfLE inf_le_left) hD
  · have he : V = ⊥ := (Opens.not_nonempty_iff_eq_bot V).mp (by simpa using hn)
    subst V
    intro a b _
    exact X.sheaf.eq_of_locally_eq' (fun i : Empty => nomatch i) ⊥
      (fun i => nomatch i) bot_le a b (fun i => nomatch i)

private theorem affine_hartogs {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) (hU : ∀ w : X, IsPrincipalIdealRing (X.presheaf.stalk w) → w ∈ U)
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] [IsIntegrallyClosed Γ(X, V)] :
    Function.Surjective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  have hg : genericPoint X ∈ U := hU _ (inferInstanceAs (IsPrincipalIdealRing X.functionField))
  have hD : Nonempty ↥((V ⊓ U : X.Opens) : Set X) := ⟨⟨genericPoint X, generic_mem_of_nonempty V, hg⟩⟩
  letI : IsFractionRing Γ(X, V) X.functionField := functionField_isFractionRing_of_isAffineOpen X V hV
  letI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  intro s
  let x := @Scheme.germToFunctionField X _ (V ⊓ U) hD s
  suffices hx : x ∈ Set.range (algebraMap Γ(X, V) X.functionField) by
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, (@Scheme.germToFunctionField_injective X _ (V ⊓ U) hD) ?_⟩
    exact (X.presheaf.germ_res_apply _ _ _ a).trans ha
  by_contra hx
  obtain ⟨p, hp, hxp⟩ := normal_domain_denominator x hx
  let w := hV.fromSpec p
  have hw : w ∈ V := by
    change w ∈ (V : Set X)
    rw [← hV.range_fromSpec]
    exact Set.mem_range_self p
  letI : Algebra Γ(X, V) (X.presheaf.stalk w) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨w, hw⟩
  letI : IsLocalization.AtPrime (X.presheaf.stalk w) p.asIdeal := hV.isLocalization_stalk' p hw
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    (X.presheaf.stalk w)
  letI := hp
  have hwu : w ∈ U := hU w (IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective)
  let xw := X.presheaf.germ (V ⊓ U) w ⟨hw, hwu⟩ s
  have hxw : algebraMap (X.presheaf.stalk w) X.functionField xw = x :=
    @Scheme.algebraMap_germ_eq_germToFunctionField X _ (V ⊓ U) hD w ⟨hw, hwu⟩ s
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj p.asIdeal.primeCompl xw
  apply hxp
  refine (mem_localization_iff_denominator _ _ _).2 ⟨t, t.2, mem_denominatorIdeal.2 ⟨b, ?_⟩⟩
  have he := congrArg (algebraMap (X.presheaf.stalk w) X.functionField) ht
  letI := functionField_isScalarTower X V ⟨w, hw⟩
  simpa only [map_mul, hxw, ← IsScalarTower.algebraMap_apply] using he.symm

private theorem structure_hartogs_of_integrallyClosed
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hn : ∀ V : X.Opens, IsAffineOpen V → Nonempty V → IsIntegrallyClosed Γ(X, V))
    (U : X.Opens) (hU : ∀ x : X, IsPrincipalIdealRing (X.presheaf.stalk x) → x ∈ U)
    (V : X.Opens) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  classical
  have hg : genericPoint X ∈ U := hU _ (inferInstanceAs (IsPrincipalIdealRing X.functionField))
  refine ⟨integral_restr_to_open_injective U V hg, ?_⟩
  intro s
  have hac (v : V) : ∃ W : X.Opens, IsAffineOpen W ∧ (v : X) ∈ W ∧ W ≤ V := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hv, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open v.2 V.2
    exact ⟨W, hW, hv, hWV⟩
  choose W hW hmem hle using hac
  have hcov : V ≤ ⨆ v, W v := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  have hcov' : V ⊓ U ≤ ⨆ v, W v ⊓ U := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x, hx.1⟩, hmem ⟨x, hx.1⟩, hx.2⟩
  let i (v : V) : W v ⟶ V := homOfLE (hle v)
  let j (v : V) : W v ⊓ U ⟶ V ⊓ U := homOfLE (inf_le_inf_right U (hle v))
  have hlocal (v : V) : ∃ a : Γ(X, W v),
      X.presheaf.map (homOfLE (inf_le_left : W v ⊓ U ≤ W v)).op a =
        X.presheaf.map (j v).op s := by
    letI : Nonempty (W v) := ⟨⟨v, hmem v⟩⟩
    letI := hn (W v) (hW v) inferInstance
    apply affine_hartogs U hU _ (hW v)
  choose a ha using hlocal
  have hres {A B C : X.Opens} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(X, C)) :
      X.presheaf.map f.op (X.presheaf.map g.op t) = X.presheaf.map (f ≫ g).op t := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have heq {A B : X.Opens} (f g : A ⟶ B) (t : Γ(X, B)) :
      X.presheaf.map f.op t = X.presheaf.map g.op t := congrArg (fun l : A ⟶ B => X.presheaf.map l.op t) (Subsingleton.elim f g)
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W a := by
    intro v w
    dsimp only
    apply integral_restr_to_open_injective U (W v ⊓ W w) hg
    rw [hres, hres]
    let f : (W v ⊓ W w) ⊓ U ⟶ W v ⊓ U := homOfLE (inf_le_inf_right U inf_le_left)
    let g : (W v ⊓ W w) ⊓ U ⟶ W w ⊓ U := homOfLE (inf_le_inf_right U inf_le_right)
    rw [heq _ (f ≫ homOfLE inf_le_left), heq _ (g ≫ homOfLE inf_le_left)]
    rw [← hres f, ← hres g, ha, ha, hres, hres]
    exact heq _ _ _
  obtain ⟨t, ht, _⟩ := X.sheaf.existsUnique_gluing' W V i hcov a hcompat
  refine ⟨t, X.sheaf.eq_of_locally_eq' (fun v => W v ⊓ U) (V ⊓ U) j hcov' _ _ (fun v => ?_)⟩
  change X.presheaf.map (j v).op (X.presheaf.map (homOfLE inf_le_left).op t) =
    X.presheaf.map (j v).op s
  let q : W v ⊓ U ⟶ W v := homOfLE inf_le_left
  let l : V ⊓ U ⟶ V := homOfLE inf_le_left
  calc
    _ = X.presheaf.map (j v ≫ l).op t := hres (j v) l t
    _ = X.presheaf.map (q ≫ i v).op t := heq _ _ _
    _ = X.presheaf.map q.op (X.presheaf.map (i v).op t) := (hres q (i v) t).symm
    _ = _ := by
      have htv : X.presheaf.map (i v).op t = a v := ht v
      rw [htv]
      exact ha v

private theorem structure_hartogs {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (U : X.Opens) (hU : ∀ x : X, IsPrincipalIdealRing (X.presheaf.stalk x) → x ∈ U)
    (V : X.Opens) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact structure_hartogs_of_integrallyClosed (fun W hW hne =>
    @smooth_affine_integrallyClosed k _ X _ p _ W hW hne) U hU V

open S_mo_453739

variable {X : Scheme.{u}} (U : X.Opens)

private def infRestr (V : X.Opensᵒᵖ) : V ⟶ op (V.unop ⊓ U) :=
  (homOfLE inf_le_left).op

private def infMap {V W : X.Opensᵒᵖ} (g : V ⟶ W) :
    op (V.unop ⊓ U) ⟶ op (W.unop ⊓ U) :=
  (homOfLE (inf_le_inf_right U g.unop.le)).op

set_option maxHeartbeats 800000 in
private theorem dual_presheaf_hartogs
    (H : ∀ V : X.Opensᵒᵖ, Function.Bijective (X.ringCatSheaf.obj.map (infRestr U V))) 
    (M : X.Modules) (V : X.Opensᵒᵖ) :
    Function.Bijective ((dualPresheaf M).map (infRestr U V)) := by
  classical
  let R := X.ringCatSheaf.obj
  constructor
  · intro a b h
    apply Subtype.ext
    funext W f
    apply LinearMap.ext
    intro m
    apply (H W).1
    change R.map (infRestr U W) (a.val.eval W f m) = R.map (infRestr U W) (b.val.eval W f m)
    rw [← a.property W _ f (infRestr U W) m, ← b.property W _ f (infRestr U W) m]
    exact congrArg (fun z : (dualPresheaf M).obj (op (V.unop ⊓ U)) =>
      z.val.eval _ (infMap U f) (M.val.map (infRestr U W) m)) h
  · intro a
    let e (W : X.Opensᵒᵖ) := Equiv.ofBijective (R.map (infRestr U W)) (H W)
    let l (W : X.Opensᵒᵖ) (f : V ⟶ W) (m : M.val.obj W) : R.obj W :=
      (e W).symm (a.val.eval _ (infMap U f) (M.val.map (infRestr U W) m))
    have hl (W : X.Opensᵒᵖ) (f : V ⟶ W) (m : M.val.obj W) :
        R.map (infRestr U W) (l W f m) =
          a.val.eval _ (infMap U f) (M.val.map (infRestr U W) m) :=
      (e W).apply_symm_apply _
    let b : LocalForms M V := fun W f =>
      { toFun := l W f
        map_add' := by
          intro x y
          apply (H W).1
          change R.map (infRestr U W) (l W f (x + y)) =
            R.map (infRestr U W) (l W f x + l W f y)
          rw [map_add, hl, hl, hl]
          dsimp only [LocalForms.eval]
          rw [map_add]
          exact ((a.val _ (infMap U f))).map_add _ _
        map_smul' := by
          intro c x
          apply (H W).1
          change R.map (infRestr U W) (l W f (c • x)) =
            R.map (infRestr U W) (c * l W f x)
          rw [map_mul, hl, hl]
          change a.val.eval _ (infMap U f) ((M.val.restrictₛₗ (infRestr U W)) (c • x)) = _
          rw [map_smulₛₗ]
          exact (a.val _ (infMap U f)).map_smul _ _ }
    have hr {W Z : X.Opensᵒᵖ} {B : X.Opensᵒᵖ} (f : B ⟶ W) (g : W ⟶ Z)
        (z : R.obj B) : R.map g (R.map f z) = R.map (f ≫ g) z := by
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
    have hb (W Z : X.Opensᵒᵖ) (f : V ⟶ W) (g : W ⟶ Z) (m : M.val.obj W) :
        b.eval Z (f ≫ g) (M.val.map g m) = R.map g (b.eval W f m) := by
      change l Z (f ≫ g) (M.val.map g m) = R.map g (l W f m)
      apply (H Z).1
      change R.map (infRestr U Z) (l Z (f ≫ g) (M.val.map g m)) =
        R.map (infRestr U Z) (R.map g (l W f m))
      rw [hl Z (f ≫ g) (M.val.map g m), hr g (infRestr U Z)]
      have he : (g ≫ infRestr U Z) = infRestr U W ≫ infMap U g := Subsingleton.elim _ _
      rw [he, ← hr, hl]
      rw [← M.val.map_comp_apply, he, M.val.map_comp_apply]
      exact a.property _ _ (infMap U f) (infMap U g) _
    refine ⟨⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    funext W f
    apply LinearMap.ext
    intro m
    change l W (infRestr U V ≫ f) m = a.val.eval W f m
    apply (H W).1
    change R.map (infRestr U W) (l W (infRestr U V ≫ f) m) =
      R.map (infRestr U W) (a.val.eval W f m)
    rw [hl W (infRestr U V ≫ f) m]
    exact a.property W _ f (infRestr U W) m

private def restrictToOver : X.Opens ⥤ Over U where
  obj V := Over.mk (homOfLE (inf_le_right : V ⊓ U ≤ U))
  map f := Over.homMk (homOfLE (inf_le_inf_right U f.le)) (Subsingleton.elim _ _)

private def ringToIntersections :
    X.ringCatSheaf.obj ⟶ (restrictToOver U).op ⋙ (X.ringCatSheaf.over U).obj where
  app V := X.ringCatSheaf.obj.map (infRestr U V)
  naturality {V W} f := by
    let g : op (V.unop ⊓ U) ⟶ op (W.unop ⊓ U) := (homOfLE (inf_le_inf_right U f.unop.le)).op
    change X.ringCatSheaf.obj.map f ≫ X.ringCatSheaf.obj.map (infRestr U W) =
      X.ringCatSheaf.obj.map (infRestr U V) ≫ X.ringCatSheaf.obj.map g
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun i : V ⟶ op (W.unop ⊓ U) => X.ringCatSheaf.obj.map i) (Subsingleton.elim _ _)

private noncomputable def recoverFromOver (M : X.Modules)
    (H : ∀ V : X.Opensᵒᵖ, Function.Bijective (M.val.map (infRestr U V))) :
    M.val ≅ (PresheafOfModules.pushforward (ringToIntersections U)).obj (M.over U).val := by
  refine PresheafOfModules.isoMk (fun V =>
    (LinearEquiv.ofBijective (M.val.map (infRestr U V)).hom (H V)).toModuleIso) ?_
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let g : op (V.unop ⊓ U) ⟶ op (W.unop ⊓ U) := (homOfLE (inf_le_inf_right U f.unop.le)).op
  change M.val.map (infRestr U W) (M.val.map f m) = M.val.map g (M.val.map (infRestr U V) m)
  rw [← M.val.map_comp_apply, ← M.val.map_comp_apply]
  exact M.val.congr_map_apply (Subsingleton.elim _ _) m

private noncomputable def extendIsoFromOver {M N : X.Modules}
    (hM : ∀ V : X.Opensᵒᵖ, Function.Bijective (M.val.map (infRestr U V)))
    (hN : ∀ V : X.Opensᵒᵖ, Function.Bijective (N.val.map (infRestr U V)))
    (e : M.over U ≅ N.over U) : M ≅ N :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (recoverFromOver U M hM ≪≫
      (PresheafOfModules.pushforward (ringToIntersections U)).mapIso
        ((SheafOfModules.forget _).mapIso e) ≪≫
      (recoverFromOver U N hN).symm)

private noncomputable def associatedSheafOfSheafIso (M : X.Modules) :
    associatedSheaf M.val ≅ M :=
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M

set_option maxHeartbeats 1400000 in
private theorem dual_presheaf_isSheaf {X : Scheme.{u}} (M : X.Modules) :
    TopCat.Presheaf.IsSheaf (C := Ab) (X := X.carrier) (dualPresheaf M).presheaf := by
  classical
  let O := X.ringCatSheaf.obj
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U a ha
  let V := iSup U
  let j (i : ι) : op V ⟶ op (U i) := (Opens.leSupr U i).op
  let W (B : X.Opensᵒᵖ) (i : ι) := B.unop ⊓ U i
  let b (B : X.Opensᵒᵖ) (i : ι) : B ⟶ op (W B i) := (homOfLE inf_le_left).op
  let d (B : X.Opensᵒᵖ) (i : ι) : op (U i) ⟶ op (W B i) := (homOfLE inf_le_right).op
  have hcov (B : X.Opensᵒᵖ) (f : op V ⟶ B) : B.unop ≤ iSup (W B) := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (f.unop.le hx)
    exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  have hmap {A B C : X.Opensᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (z : O.obj A) :
      O.map g (O.map f z) = O.map (f ≫ g) z := by
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
  have hagree {B : X.Opensᵒᵖ} (i l : ι)
      (f : op (U i) ⟶ B) (g : op (U l) ⟶ B) (m : M.val.obj B) :
      (a i).val.eval B f m = (a l).val.eval B g m := by
    let H := U i ⊓ U l
    let fi : op (U i) ⟶ op H := (homOfLE inf_le_left).op
    let fl : op (U l) ⟶ op H := (homOfLE inf_le_right).op
    let t : op H ⟶ B := (homOfLE (le_inf f.unop.le g.unop.le)).op
    exact congrArg (fun s : (dualPresheaf M).obj (op H) => s.val.eval B t m) (ha i l)
  let loc (B : X.Opensᵒᵖ) (m : M.val.obj B) (i : ι) : O.obj (op (W B i)) :=
    (a i).val.eval _ (d B i) (M.val.map (b B i) m)
  have hloc (B : X.Opensᵒᵖ) (m : M.val.obj B) :
      TopCat.Presheaf.IsCompatible X.sheaf.obj (W B) (loc B m) := by
    intro i l
    let Q := W B i ⊓ W B l
    let i' : op (W B i) ⟶ op Q := (homOfLE inf_le_left).op
    let l' : op (W B l) ⟶ op Q := (homOfLE inf_le_right).op
    change X.ringCatSheaf.obj.map i' (loc B m i) = X.ringCatSheaf.obj.map l' (loc B m l)
    dsimp only [loc]
    calc
      _ = (a i).val.eval (op Q) (d B i ≫ i') (M.val.map i' (M.val.map (b B i) m)) :=
        ((a i).property (op (W B i)) (op Q) (d B i) i' (M.val.map (b B i) m)).symm
      _ = (a l).val.eval (op Q) (d B l ≫ l') (M.val.map l' (M.val.map (b B l) m)) := by
        rw [← M.val.map_comp_apply, ← M.val.map_comp_apply]
        exact hagree i l _ _ _
      _ = _ := (a l).property (op (W B l)) (op Q) (d B l) l' (M.val.map (b B l) m)
  have hex (B : X.Opensᵒᵖ) (f : op V ⟶ B) (m : M.val.obj B) :
      ∃ s : O.obj B, ∀ i, O.map (b B i) s = loc B m i := by
    obtain ⟨s, hs, _⟩ := X.sheaf.existsUnique_gluing' (W B) B.unop
      (fun i => (b B i).unop) (hcov B f) (loc B m) (hloc B m)
    exact ⟨s, fun i => hs i⟩
  let ext (B : X.Opensᵒᵖ) (f : op V ⟶ B) (m : M.val.obj B) :
      O.obj B := (hex B f m).choose
  have hext (B : X.Opensᵒᵖ) (f : op V ⟶ B) (m : M.val.obj B) (i : ι) :
      O.map (b B i) (ext B f m) = loc B m i := (hex B f m).choose_spec i
  have heq (B : X.Opensᵒᵖ) (f : op V ⟶ B) (s t : O.obj B)
      (h : ∀ i, O.map (b B i) s = O.map (b B i) t) : s = t :=
    X.sheaf.eq_of_locally_eq' (W B) B.unop (fun i => (b B i).unop) (hcov B f) s t h
  let b' : LocalForms M (op V) := fun B f =>
    { toFun := ext B f
      map_add' := by
        intro m n
        refine heq B f _ _ (fun i => ?_)
        change O.map (b B i) (ext B f (m + n)) = O.map (b B i) (ext B f m + ext B f n)
        rw [map_add, hext B f (m + n) i, hext B f m i, hext B f n i]
        dsimp only [loc, LocalForms.eval]
        rw [map_add]
        exact ((a i).val _ (d B i)).map_add _ _
      map_smul' := by
        intro c m
        refine heq B f _ _ (fun i => ?_)
        change O.map (b B i) (ext B f (c • m)) = O.map (b B i) (c * ext B f m)
        rw [map_mul, hext B f (c • m) i, hext B f m i]
        change (a i).val.eval _ (d B i) ((M.val.restrictₛₗ (b B i)) (c • m)) = _
        rw [map_smulₛₗ]
        exact ((a i).val _ (d B i)).map_smul _ _ }
  have hb (B D : X.Opensᵒᵖ) (f : op V ⟶ B) (g : B ⟶ D) (m : M.val.obj B) :
      b'.eval D (f ≫ g) (M.val.map g m) = O.map g (b'.eval B f m) := by
    change ext D (f ≫ g) (M.val.map g m) = O.map g (ext B f m)
    refine heq D (f ≫ g) _ _ (fun i => ?_)
    let g' : op (W B i) ⟶ op (W D i) := (homOfLE (inf_le_inf_right _ g.unop.le)).op
    have hh : g ≫ b D i = b B i ≫ g' := Subsingleton.elim _ _
    rw [hext D (f ≫ g) (M.val.map g m) i, hmap g (b D i), hh, ← hmap (b B i) g', hext B f m i]
    change loc D (M.val.map g m) i = X.ringCatSheaf.obj.map g' (loc B m i)
    dsimp only [loc]
    calc
      _ = (a i).val.eval (op (W D i)) (d B i ≫ g')
          (M.val.map g' (M.val.map (b B i) m)) := by
        rw [← M.val.map_comp_apply, ← M.val.map_comp_apply, hh]
        rfl
      _ = _ := (a i).property (op (W B i)) (op (W D i)) (d B i) g' (M.val.map (b B i) m)
  refine ⟨⟨b', hb⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext B f
    apply LinearMap.ext
    intro m
    change ext B (j i ≫ f) m = (a i).val.eval B f m
    refine heq B (j i ≫ f) _ _ (fun l => ?_)
    rw [hext B (j i ≫ f) m l]
    change loc B m l = X.ringCatSheaf.obj.map (b B l) ((a i).val.eval B f m)
    exact (hagree l i _ _ _).trans ((a i).property B (op (W B l)) f (b B l) m)
  · intro c hc
    apply Subtype.ext
    funext B f
    apply LinearMap.ext
    intro m
    change c.val.eval B f m = ext B f m
    refine heq B f _ _ (fun i => ?_)
    rw [hext B f m i]
    change X.ringCatSheaf.obj.map (b B i) (c.val.eval B f m) = loc B m i
    refine (c.property B (op (W B i)) f (b B i) m).symm.trans ?_
    exact congrArg (fun z : (dualPresheaf M).obj (op (U i)) =>
      z.val.eval _ (d B i) (M.val.map (b B i) m)) (hc i)

private theorem bijective_of_commuting_equivalences {A B C D : Type*}
    {f : A → B} {g : C → D} {s : A → C} {t : B → D}
    (hs : Function.Bijective s) (ht : Function.Bijective t)
    (h : ∀ a, t (f a) = g (s a)) (hg : Function.Bijective g) : Function.Bijective f := by
  constructor
  · intro a b hab
    apply hs.1
    apply hg.1
    rw [← h, ← h, hab]
  · intro b
    obtain ⟨c, hc⟩ := hg.2 (t b)
    obtain ⟨a, ha⟩ := hs.2 c
    exact ⟨a, ht.1 (by rw [h, ha, hc])⟩

private theorem dual_hartogs
    (H : ∀ V : X.Opensᵒᵖ, Function.Bijective (X.ringCatSheaf.obj.map (infRestr U V)))
    (M : X.Modules) (V : X.Opensᵒᵖ) :
    Function.Bijective ((dual M).val.map (infRestr U V)) := by
  let M' : X.Modules := ⟨dualPresheaf M, dual_presheaf_isSheaf M⟩
  let e : dual M ≅ M' := associatedSheafOfSheafIso M'
  apply bijective_of_commuting_equivalences
    (s := e.hom.val.app V) (t := e.hom.val.app (op (V.unop ⊓ U)))
    (g := (dualPresheaf M).map (infRestr U V))
  · exact ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation X.ringCatSheaf V).mapIso e).hom
  · exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation X.ringCatSheaf (op (V.unop ⊓ U))).mapIso e).hom
  · intro a
    exact PresheafOfModules.naturality_apply e.hom.val (infRestr U V) a
  · exact dual_presheaf_hartogs U H M V

private theorem localizedModule_free_at_PID {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] (p : PrimeSpectrum R)
    [IsPrincipalIdealRing (Localization.AtPrime p.asIdeal)] :
    ∃ f : R, f ∉ p.asIdeal ∧
      Module.Free (Localization.Away f) (LocalizedModule.Away f M) := by
  haveI : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) :=
    Module.free_of_finite_type_torsion_free'
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (Localization.AtPrime p.asIdeal)
  exact ⟨f, hf, hfree⟩

private theorem sections_torsionFree {X : Scheme.{u}} [IsIntegral X]
    {M : X.Modules} (hM : IsTorsionFree M) (V : X.Opens) [Nonempty V] :
    Module.IsTorsionFree (X.ringCatSheaf.obj.obj (op V)) (M.val.obj (op V)) := by
  haveI : IsDomain (X.ringCatSheaf.obj.obj (op V)) := inferInstanceAs (IsDomain Γ(X, V))
  apply (Module.isTorsionFree_iff_smul_eq_zero).2
  intro a b h
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (hM V inferInstance a ha b h)

private noncomputable def exteriorZeroIso (M : X.Modules) :
    exterior M 0 ≅ structureModule X := by
  let e : exteriorPresheaf (R := X.presheaf) M.val 0 ≅ (structureModule X).val := by
    refine PresheafOfModules.isoMk (fun U => ModuleCat.exteriorPower.iso₀ (M.val.obj U)) ?_
    intro U V f
    apply ModuleCat.exteriorPower.hom_ext
    apply ModuleCat.AlternatingMap.ext
    intro m
    change (ModuleCat.exteriorPower.iso₀ (M.val.obj V)).hom
        (exteriorRestriction M.val 0 f (ModuleCat.exteriorPower.mk m)) =
      X.ringCatSheaf.obj.map f ((ModuleCat.exteriorPower.iso₀ (M.val.obj U)).hom
        (ModuleCat.exteriorPower.mk m))
    rw [show exteriorRestriction M.val 0 f (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (M := M.val.obj V) (M.val.map f ∘ m) from
      ModuleCat.exteriorPower.desc_mk _ _]
    rw [ModuleCat.exteriorPower.iso₀_hom_apply, ModuleCat.exteriorPower.iso₀_hom_apply, map_one]
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    associatedSheafOfSheafIso _

set_option maxHeartbeats 800000 in
private noncomputable def dualUnitIso : dual (structureModule X) ≅ structureModule X := by
  let R := X.ringCatSheaf.obj
  let M := structureModule X
  let eval (U : X.Opensᵒᵖ) : compatibleForms M U →ₗ[R.obj U] R.obj U :=
    { toFun := fun a => a.val.eval U (𝟙 U) (1 : R.obj U)
      map_add' := by intros; rfl
      map_smul' := by
        intro c a
        change R.map (𝟙 U) c * a.val.eval U (𝟙 U) (1 : R.obj U) = c * a.val.eval U (𝟙 U) (1 : R.obj U)
        simp }
  have he (U V : X.Opensᵒᵖ) (a : compatibleForms M U) (f : U ⟶ V) (m : R.obj V) :
      a.val.eval V f m = m * R.map f (eval U a) := by
    have h := a.property U V (𝟙 U) f (1 : R.obj U)
    change a.val.eval V _ (R.map f 1) = _ at h
    rw [Category.id_comp, map_one] at h
    let l : (R.obj V) →ₗ[R.obj V] (R.obj V) := a.val V f
    calc
      a.val.eval V f m = l (m • (1 : R.obj V)) := by
        rw [smul_eq_mul, mul_one]
        rfl
      _ = m * R.map f (eval U a) := by rw [l.map_smul]; exact congrArg (m * ·) h
  let aIso (U : X.Opensᵒᵖ) : (dualPresheaf M).obj U ≅ M.val.obj U :=
    (LinearEquiv.ofBijective (eval U) (by
      constructor
      · intro a a' h
        apply Subtype.ext
        funext V f
        apply LinearMap.ext
        intro m
        exact (he U V a f m).trans ((congrArg (fun c => (show R.obj V from m) * R.map f c) h).trans (he U V a' f m).symm)
      · intro c
        let a : LocalForms M U := fun V f =>
          { toFun := fun m => (show R.obj V from m) * (R.map f c : R.obj V)
            map_add' := by
              intro m n
              exact add_mul (show R.obj V from m) (show R.obj V from n) (R.map f c)
            map_smul' := by
              intro b m
              exact mul_assoc b (show R.obj V from m) (R.map f c) }
        have ha : a ∈ compatibleForms M U := by
          intro V W f g m
          change (R.map g m : R.obj W) * R.map (f ≫ g) c = R.map g ((show R.obj V from m) * R.map f c)
          rw [map_mul, Functor.map_comp, ConcreteCategory.comp_apply]
        refine ⟨⟨a, ha⟩, ?_⟩
        change 1 * R.map (𝟙 U) c = c
        simp)).toModuleIso
  let e : dualPresheaf M ≅ M.val := by
    refine PresheafOfModules.isoMk aIso (fun {U V} f => ?_)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a.val.eval V (f ≫ 𝟙 V) (1 : R.obj V) = R.map f (eval U a)
    rw [Category.comp_id]
    exact (he U V a f (1 : R.obj V)).trans (one_mul _)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    associatedSheafOfSheafIso _

private noncomputable def dualMap {M N : X.Modules} (e : M ⟶ N) :
    dualPresheaf N ⟶ dualPresheaf M where
  app U := ModuleCat.ofHom
    { toFun := fun a => ⟨fun V f => (a.val V f).comp (e.val.app V).hom, by
        intro V W f g x
        change a.val.eval W (f ≫ g) (e.val.app W (M.val.map g x)) =
          X.ringCatSheaf.obj.map g (a.val.eval V f (e.val.app V x))
        rw [PresheafOfModules.naturality_apply]
        exact a.property _ _ _ _ _⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

set_option maxHeartbeats 800000 in
private noncomputable def dualIso {M N : X.Modules} (e : M ≅ N) :
    dual N ≅ dual M := by
  let i : dualPresheaf N ≅ dualPresheaf M :=
    { hom := dualMap e.hom
      inv := dualMap e.inv
      hom_inv_id := by
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        funext V f
        apply LinearMap.ext
        intro x
        change a.val.eval V f (e.hom.val.app V (e.inv.val.app V x)) = a.val.eval V f x
        exact congrArg (a.val.eval V f) (CategoryTheory.congr_fun
          (congrArg (fun f : N ⟶ N => f.val.app V) e.inv_hom_id) x)
      inv_hom_id := by
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        funext V f
        apply LinearMap.ext
        intro x
        change a.val.eval V f (e.inv.val.app V (e.hom.val.app V x)) = a.val.eval V f x
        exact congrArg (a.val.eval V f) (CategoryTheory.congr_fun
          (congrArg (fun f : M ⟶ M => f.val.app V) e.hom_inv_id) x) }
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso i

private theorem zeroResolution [IsIntegral X] {F : X.Modules} {r : ℕ} (hRank : HasGenericRank F r)
    (C : ChainComplex (X.Modules) ℕ) (aug : C.X 0 ≅ F)
    (hExact : C.ExactAt 0) (hBound : Limits.IsZero (C.X 1)) (ranks : ℕ → ℕ) :
    Nonempty (dual (dual (exterior F r)) ≅ resolutionDet (fun j => C.X (j + 1)) ranks 0) := by
  have hz : Limits.IsZero (C.X 0) := by
    have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
    have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
      ComplexShape.next_eq_self' _ _ (by simp)
    have h : (C.sc' 1 0 0).Exact := (C.exactAt_iff' 1 0 0 hprev hnext).1 hExact
    refine h.isZero_X₂ ?_ ?_
    · change C.d 1 0 = 0
      exact hBound.eq_of_src _ _
    · change C.d 0 0 = 0
      exact C.shape 0 0 (by simp)
  have hzF : Limits.IsZero F := Limits.IsZero.of_iso hz aug.symm
  obtain ⟨V, hV, hne, hcr⟩ := hRank
  have hzs : Limits.IsZero (F.val.obj (op V)) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    exact congrArg (fun f : F ⟶ F => f.val.app (op V))
      (hzF.eq_of_src (𝟙 F) 0)
  letI := ModuleCat.isZero_iff_subsingleton.mp hzs
  letI : Nonempty V := hne
  haveI : Nontrivial (X.ringCatSheaf.obj.obj (op V)) := inferInstanceAs (Nontrivial Γ(X, V))
  rw [rank_subsingleton'] at hcr
  have hr : r = 0 := by exact_mod_cast hcr.symm
  subst r
  exact ⟨dualIso (dualIso (exteriorZeroIso F)) ≪≫ (dualIso (dualUnitIso (X := X))).symm ≪≫
    dualUnitIso⟩

private theorem alternating_apply_basis {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}
    (b : Module.Basis (Fin n) R M) (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = b.det v • f b := by
  have he : f = (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det := by
    refine Module.Basis.ext_alternating b fun i hi => ?_
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (b ∘ σ) = ((LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  exact DFunLike.congr_fun he v

private noncomputable def topExteriorEquiv {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    (⋀[R]^n M) ≃ₗ[R] R := by
  let f : (⋀[R]^n M) →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv b.det
  let g : R →ₗ[R] (⋀[R]^n M) :=
    LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R n b)
  refine LinearEquiv.ofLinear f g ?_ ?_
  · ext
    simp [f, g, Module.Basis.det_self]
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change f (exteriorPower.ιMulti R n v) • exteriorPower.ιMulti R n b =
      exteriorPower.ιMulti R n v
    rw [show f (exteriorPower.ιMulti R n v) = b.det v from
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det v]
    exact (alternating_apply_basis b (exteriorPower.ιMulti R n) v).symm

private theorem topExteriorEquiv_apply_ιMulti {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) (v : Fin n → M) :
    topExteriorEquiv b (exteriorPower.ιMulti R n v) = b.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det v

private theorem basisDet_prod_triangular {R A B A' B' I J : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : Module.Basis I R A) (b : Module.Basis J R B)
    (a' : Module.Basis I R A') (b' : Module.Basis J R B')
    (f : A →ₗ[R] A') (g : B →ₗ[R] B') (h : B →ₗ[R] A') :
    (a'.prod b').det (Sum.elim (fun i => (f (a i), 0)) (fun j => (h (b j), g (b j)))) =
    a'.det (f ∘ a) * b'.det (g ∘ b) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : (a'.prod b').toMatrix (Sum.elim (fun i => (f (a i), 0)) (fun j => (h (b j), g (b j)))) =
    Matrix.fromBlocks (a'.toMatrix (f ∘ a)) (fun i j => a'.repr (h (b j)) i)
      0 (b'.toMatrix (g ∘ b)) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change b'.repr (0 : B') i = 0
        simp
      | inr j => rfl
  rw [hm]
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _


private noncomputable def splitBasis {R K Q E : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]
    [AddCommGroup E] [Module R E] {a b m : ℕ}
    (α : Module.Basis (Fin a) R K) (β : Module.Basis (Fin b) R Q)
    (e : (K × Q) ≃ₗ[R] E) (σ : Fin a ⊕ Fin b ≃ Fin m) :
    Module.Basis (Fin m) R E :=
  ((α.prod β).map e).reindex σ

private theorem splitBasis_det {R K Q E : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]
    [AddCommGroup E] [Module R E] {a b m : ℕ}
    (α α' : Module.Basis (Fin a) R K) (β β' : Module.Basis (Fin b) R Q)
    (e e' : (K × Q) ≃ₗ[R] E) (σ : Fin a ⊕ Fin b ≃ Fin m)
    (hK : ∀ x, e (x, 0) = e' (x, 0))
    (hQ : ∀ v, (e'.symm (e v)).2 = v.2) :
    (splitBasis α' β' e' σ).det (splitBasis α β e σ) =
      α'.det α * β'.det β := by
  classical
  let f := e.trans e'.symm
  let h : Q →ₗ[R] K := LinearMap.fst R K Q ∘ₗ f.toLinearMap ∘ₗ LinearMap.inr R K Q
  rw [splitBasis, Module.Basis.det_reindex]
  have hv : ((splitBasis α β e σ : Fin m → E) ∘ σ) = fun i => e ((α.prod β) i) := by
    funext i
    simp [splitBasis]
  rw [hv]
  have hd : ((α'.prod β').map e').det (fun i => e ((α.prod β) i)) =
      (α'.prod β').det (fun i => f ((α.prod β) i)) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    rfl
  rw [hd]
  let v : Fin a ⊕ Fin b → K × Q :=
    Sum.elim (fun i => (α i, 0)) (fun j => (h (β j), β j))
  have hf : (fun i => f ((α.prod β) i)) = v := by
    funext i
    cases i with
    | inl i =>
      rw [Module.Basis.prod_apply]
      change e'.symm (e (α i, 0)) = (α i, 0)
      rw [hK, LinearEquiv.symm_apply_apply]
    | inr j =>
      rw [Module.Basis.prod_apply]
      apply Prod.ext
      · rfl
      · exact hQ (0, β j)
  have htri := basisDet_prod_triangular α β α' β' (LinearMap.id : K →ₗ[R] K)
    (LinearMap.id : Q →ₗ[R] Q) h
  exact (congrArg (α'.prod β').det hf).trans htri

section DeterminantFrames

open CategoryTheory.Functor (whiskerLeft)
open CategoryTheory.Limits
open scoped TensorProduct

private noncomputable abbrev presheafOver (U : X.Opens) :=
  PresheafOfModules.pushforward (F := Over.forget U) (𝟙 (X.ringCatSheaf.over U).obj)

private noncomputable abbrev associatedUnit (P : X.PresheafOfModules) :
    P ⟶ (associatedSheaf P).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

private theorem associatedUnitOver_isIso (P : X.PresheafOfModules) (U : X.Opens)
    (Q : SheafOfModules.{u} (X.ringCatSheaf.over U))
    (e : (presheafOver U).obj P ≅ Q.val) :
    IsIso (show Q ⟶ (associatedSheaf P).over U from
      ⟨e.inv ≫ (presheafOver U).map (associatedUnit P)⟩) := by
  let L := (Over.forget U)
  let J := Opens.grothendieckTopology X.carrier
  let η : P ⟶ (associatedSheaf P).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  let f : Q ⟶ (associatedSheaf P).over U :=
    ⟨e.inv ≫ (presheafOver U).map η⟩
  let forgetQ := SheafOfModules.toSheaf.{u} (X.ringCatSheaf.over U)
  let a := ((PresheafOfModules.toPresheaf _).mapIso e).inv
  let b := whiskerLeft L.op (toSheafify J P.presheaf)
  haveI : IsIso a := by dsimp only [a]; infer_instance
  have haI : Presheaf.IsLocallyInjective (J.over U) a := inferInstance
  have haS : Presheaf.IsLocallySurjective (J.over U) a := inferInstance
  have hbI : Presheaf.IsLocallyInjective (J.over U) b :=
    Presheaf.isLocallyInjective_whisker (J.over U) J L _
  have hbS : Presheaf.IsLocallySurjective (J.over U) b :=
    Presheaf.isLocallySurjective_whisker (J.over U) J L _
  have hf : (forgetQ.map f).hom =
      a ≫ b := rfl
  haveI : IsIso (forgetQ.map f) := by
    apply (Sheaf.isLocallyBijective_iff_isIso _).mp
    constructor
    · change Presheaf.IsLocallyInjective (J.over U) (forgetQ.map f).hom
      rw [hf]
      exact @Presheaf.isLocallyInjective_comp _ _ _ _ _ _ _ _ (J.over U) _ _ _ a b haI hbI
    · change Presheaf.IsLocallySurjective (J.over U) (forgetQ.map f).hom
      rw [hf]
      exact @Presheaf.isLocallySurjective_comp _ _ (J.over U) _ _ _ _ _ _ _ _ _ a b haS hbS
  exact isIso_of_reflects_iso f forgetQ


private def IsFrame (P : X.PresheafOfModules) {U : X.Opensᵒᵖ} (s : P.obj U) : Prop :=
  ∀ (V : X.Opensᵒᵖ) (f : U ⟶ V),
    Function.Bijective (fun c : X.ringCatSheaf.obj.obj V => c • P.restrictₛₗ f s)

private theorem frame_restrict {P : X.PresheafOfModules} {U V : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) (f : U ⟶ V) : IsFrame (U := V) P (P.restrictₛₗ f s) := by
  intro W g
  have he : P.restrictₛₗ (f ≫ g) s = P.restrictₛₗ g (P.restrictₛₗ f s) :=
    P.map_comp_apply f g s
  simpa only [he] using h W (f ≫ g)

private theorem frame_bijective {P : X.PresheafOfModules} {U : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) :
    Function.Bijective (fun c : X.ringCatSheaf.obj.obj U => c • s) := by
  have he : P.restrictₛₗ (𝟙 U) s = s :=
    CategoryTheory.congr_fun (P.map_id U) s
  simpa only [he] using h U (𝟙 U)

set_option maxHeartbeats 800000 in
private noncomputable def frameIso {P : X.PresheafOfModules} {U : X.Opens}
    {s : P.obj (op U)} (h : IsFrame P s) :
    ((structureModule X).over U).val ≅ (presheafOver U).obj P := by
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · let f : op U ⟶ op V.unop.left := V.unop.hom.op
    exact (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton _ _ (P.map f s)) (h _ f)).toModuleIso
  · intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    let g := (Over.forget U).op.map f
    let y : X.ringCatSheaf.obj.obj (op V.unop.left) := c
    let z : X.ringCatSheaf.obj.obj (op W.unop.left) := X.ringCatSheaf.obj.map g y
    change z • P.restrictₛₗ W.unop.hom.op s =
      P.restrictₛₗ g (y • P.restrictₛₗ V.unop.hom.op s)
    have he : (P.restrictₛₗ W.unop.hom.op s : P.obj (op W.unop.left)) =
        P.restrictₛₗ g (P.restrictₛₗ V.unop.hom.op s) :=
      P.map_comp_apply V.unop.hom.op g s
    exact (congrArg (fun m : P.obj (op W.unop.left) => z • m) he).trans
      ((P.restrictₛₗ g).map_smulₛₗ _ _).symm

set_option maxHeartbeats 800000 in
private theorem associatedUnit_frame {P : X.PresheafOfModules} {U : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) :
    IsFrame (associatedSheaf P).val ((associatedUnit P).app U s) := by
  let Q := (structureModule X).over U.unop
  let e := frameIso (U := U.unop) h
  let f : Q ⟶ (associatedSheaf P).over U.unop :=
    ⟨e.hom ≫ (presheafOver U.unop).map (associatedUnit P)⟩
  haveI : IsIso f := associatedUnitOver_isIso P U.unop Q e.symm
  intro V g
  let W : Over U.unop := Over.mk g.unop
  have he := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation (X.ringCatSheaf.over U.unop) (op W)).map f)
  change Function.Bijective (fun c : X.ringCatSheaf.obj.obj V =>
    (associatedUnit P).app V (c • P.restrictₛₗ g s)) at he
  have hh (c : X.ringCatSheaf.obj.obj V) :
      c • (associatedSheaf P).val.restrictₛₗ g ((associatedUnit P).app U s) =
        (associatedUnit P).app V (c • P.restrictₛₗ g s) := by
    exact (congrArg (c • ·) (PresheafOfModules.naturality_apply (associatedUnit P) g s).symm).trans
      (((associatedUnit P).app V).hom.map_smul _ _).symm
  simpa only [hh] using he

private noncomputable def exteriorSection (M : X.Modules) (n : ℕ) {U : X.Opensᵒᵖ}
    (b : Fin n → M.val.obj U) : (exterior M n).val.obj U :=
  (associatedUnit (exteriorPresheaf (R := X.presheaf) M.val n)).app U
    (ModuleCat.exteriorPower.mk b)

private theorem exteriorSection_restrict (M : X.Modules) (n : ℕ) {U V : X.Opensᵒᵖ}
    (f : U ⟶ V) (b : Fin n → M.val.obj U) :
    (exterior M n).val.map f (exteriorSection M n b) =
      exteriorSection M n (M.val.map f ∘ b) := by
  let P : X.PresheafOfModules := exteriorPresheaf (R := X.presheaf) M.val n
  have he : P.restrictₛₗ f (ModuleCat.exteriorPower.mk b) =
      ModuleCat.exteriorPower.mk (M := M.val.obj V) (M.val.restrictₛₗ f ∘ b) :=
    ModuleCat.exteriorPower.desc_mk _ _
  exact (PresheafOfModules.naturality_apply (associatedUnit P) f
    (ModuleCat.exteriorPower.mk b)).symm.trans
    (congrArg (fun t => (associatedUnit P).app V t) he)

private theorem exteriorSection_frame (M : X.Modules) (n : ℕ) {U : X.Opensᵒᵖ}
    (b : Fin n → M.val.obj U)
    (hb : ∀ (V : X.Opensᵒᵖ) (f : U ⟶ V),
      ∃ c : Module.Basis (Fin n) (X.ringCatSheaf.obj.obj V) (M.val.obj V),
      ∀ i, c i = M.val.map f (b i)) :
    IsFrame (exterior M n).val (exteriorSection M n b) := by
  apply associatedUnit_frame
  intro V f
  obtain ⟨c, hc⟩ := hb V f
  let P : X.PresheafOfModules := exteriorPresheaf (R := X.presheaf) M.val n
  have he' : P.restrictₛₗ f (ModuleCat.exteriorPower.mk b) =
      ModuleCat.exteriorPower.mk (M := M.val.obj V) (M.val.restrictₛₗ f ∘ b) :=
    ModuleCat.exteriorPower.desc_mk _ _
  change Function.Bijective (fun a : X.ringCatSheaf.obj.obj V =>
    a • (show P.obj V from P.restrictₛₗ f (ModuleCat.exteriorPower.mk b)))
  rw [he']
  change Function.Bijective (fun a : X.ringCatSheaf.obj.obj V =>
    a • exteriorPower.ιMulti (X.ringCatSheaf.obj.obj V) n (M.val.restrictₛₗ f ∘ b))
  rw [show M.val.restrictₛₗ f ∘ b = c from (funext hc).symm]
  have he : ∀ a : X.ringCatSheaf.obj.obj V,
      topExteriorEquiv c (a • exteriorPower.ιMulti _ n c) = a := by
    intro a
    rw [_root_.map_smul, topExteriorEquiv_apply_ιMulti, Module.Basis.det_self, smul_eq_mul, mul_one]
  constructor
  · intro a b h
    exact (he a).symm.trans ((congrArg (topExteriorEquiv c) h).trans (he b))
  · intro m
    exact ⟨topExteriorEquiv c m, (topExteriorEquiv c).injective (he _)⟩

private theorem exteriorSection_change (M : X.Modules) (n : ℕ) {U : X.Opensᵒᵖ}
    (c : Module.Basis (Fin n) (X.ringCatSheaf.obj.obj U) (M.val.obj U))
    (b : Fin n → M.val.obj U) :
    exteriorSection M n b = c.det b • exteriorSection M n c := by
  let P : X.PresheafOfModules := exteriorPresheaf (R := X.presheaf) M.val n
  let η := ((associatedUnit P).app U).hom
  change η (ModuleCat.exteriorPower.mk b) = c.det b • η (ModuleCat.exteriorPower.mk c)
  exact (congrArg η (alternating_apply_basis c (exteriorPower.ιMulti _ n) b)).trans
    (η.map_smul _ _)

private theorem restrict_comp (P : X.PresheafOfModules) {U V W : X.Opensᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) (m : P.obj U) :
    P.restrictₛₗ (f ≫ g) m = P.restrictₛₗ g (P.restrictₛₗ f m) :=
  P.map_comp_apply f g m

private theorem restrict_congr (P : X.PresheafOfModules) {U V : X.Opensᵒᵖ}
    {f g : U ⟶ V} (h : f = g) (m : P.obj U) :
    P.restrictₛₗ f m = P.restrictₛₗ g m := by rw [h]

private noncomputable def frameCoeff {P : X.PresheafOfModules} {U : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) {V : X.Opensᵒᵖ} (f : U ⟶ V) :
    P.obj V ≃ₗ[X.ringCatSheaf.obj.obj V] X.ringCatSheaf.obj.obj V :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (P.restrictₛₗ f s)) (h V f)).symm

private theorem frameCoeff_smul {P : X.PresheafOfModules} {U : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) {V : X.Opensᵒᵖ} (f : U ⟶ V) (m : P.obj V) :
    frameCoeff h f m • P.restrictₛₗ f s = m :=
  (frameCoeff h f).symm_apply_apply m

private theorem frameCoeff_apply_smul {P : X.PresheafOfModules} {U : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) {V : X.Opensᵒᵖ} (f : U ⟶ V)
    (c : X.ringCatSheaf.obj.obj V) :
    frameCoeff h f (c • P.restrictₛₗ f s) = c :=
  (frameCoeff h f).apply_symm_apply c

private theorem frameCoeff_naturality {P : X.PresheafOfModules} {U : X.Opensᵒᵖ}
    {s : P.obj U} (h : IsFrame P s) {V W : X.Opensᵒᵖ} (f : U ⟶ V) (g : V ⟶ W)
    (m : P.obj V) :
    frameCoeff h (f ≫ g) (P.restrictₛₗ g m) =
      X.ringCatSheaf.obj.map g (frameCoeff h f m) := by
  apply (h W (f ≫ g)).injective
  change frameCoeff h (f ≫ g) (P.restrictₛₗ g m) • P.restrictₛₗ (f ≫ g) s = _ • _
  rw [frameCoeff_smul, restrict_comp]
  exact ((congrArg (P.restrictₛₗ g) (frameCoeff_smul h f m)).symm.trans
    ((P.restrictₛₗ g).map_smulₛₗ (frameCoeff h f m) (P.restrictₛₗ f s)))

private noncomputable def rawDualFrame {M : X.Modules} {U : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) : (dualPresheaf M).obj U :=
  ⟨fun _ f => (frameCoeff h f).toLinearMap, fun _ _ f g m => frameCoeff_naturality h f g m⟩

private theorem rawDualFrame_eval {M : X.Modules} {U V : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) (f : U ⟶ V) (m : M.val.obj V) :
    (rawDualFrame h).val.eval V f m = frameCoeff h f m := rfl

private theorem rawDualFrame_restrict {M : X.Modules} {U V : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) (f : U ⟶ V) :
    (dualPresheaf M).restrictₛₗ f (rawDualFrame h) = rawDualFrame (frame_restrict h f) := by
  apply Subtype.ext
  funext W g
  apply LinearMap.ext
  intro m
  change frameCoeff h (f ≫ g) m = frameCoeff (frame_restrict h f) g m
  apply (h W (f ≫ g)).injective
  change frameCoeff h (f ≫ g) m • M.val.restrictₛₗ (f ≫ g) s = _ • _
  rw [frameCoeff_smul, restrict_comp]
  exact (frameCoeff_smul (frame_restrict h f) g m).symm

private theorem rawDualFrame_isFrame {M : X.Modules} {U : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) : IsFrame (dualPresheaf M) (rawDualFrame h) := by
  intro V f
  let eval (a : (dualPresheaf M).obj V) : X.ringCatSheaf.obj.obj V :=
    a.val.eval V (𝟙 V) (M.val.restrictₛₗ f s)
  have he (c : X.ringCatSheaf.obj.obj V) :
      eval (c • (dualPresheaf M).restrictₛₗ f (rawDualFrame h)) = c := by
    change X.ringCatSheaf.obj.map (𝟙 V) c * frameCoeff h (f ≫ 𝟙 V) (M.val.restrictₛₗ f s) = c
    have hid : X.ringCatSheaf.obj.map (𝟙 V) c = c :=
      ConcreteCategory.congr_hom (X.ringCatSheaf.obj.map_id V) c
    rw [Category.comp_id, hid,
      ← one_smul (X.ringCatSheaf.obj.obj V) (M.val.restrictₛₗ f s), frameCoeff_apply_smul, mul_one]
  constructor
  · intro a b hab
    exact (he a).symm.trans ((congrArg eval hab).trans (he b))
  · intro a
    refine ⟨eval a, ?_⟩
    apply Subtype.ext
    funext W g
    apply LinearMap.ext
    intro m
    change X.ringCatSheaf.obj.map g (eval a) * frameCoeff h (f ≫ g) m = a.val.eval W g m
    have ha := a.property V W (𝟙 V) g (M.val.restrictₛₗ f s)
    rw [Category.id_comp] at ha
    rw [← ha, mul_comm]
    let l : M.val.obj W →ₗ[X.ringCatSheaf.obj.obj W] X.ringCatSheaf.obj.obj W := a.val W g
    change frameCoeff h (f ≫ g) m • l (M.val.restrictₛₗ g (M.val.restrictₛₗ f s)) = l m
    rw [← l.map_smul, ← restrict_comp, frameCoeff_smul]

private theorem rawDualFrame_scale {M : X.Modules} {U : X.Opensᵒᵖ}
    {s t : M.val.obj U} (hs : IsFrame M.val s) (ht : IsFrame M.val t)
    (a : (X.ringCatSheaf.obj.obj U)ˣ) (h : s = (a : X.ringCatSheaf.obj.obj U) • t) :
    rawDualFrame hs = (↑a⁻¹ : X.ringCatSheaf.obj.obj U) • rawDualFrame ht := by
  apply Subtype.ext
  funext V f
  apply LinearMap.ext
  intro m
  change frameCoeff hs f m = X.ringCatSheaf.obj.map f (↑a⁻¹ : X.ringCatSheaf.obj.obj U) *
    frameCoeff ht f m
  apply (hs V f).injective
  change frameCoeff hs f m • M.val.restrictₛₗ f s = _ • _
  rw [frameCoeff_smul, h, map_smulₛₗ, smul_smul]
  have hh : (X.ringCatSheaf.obj.map f (↑a⁻¹ : X.ringCatSheaf.obj.obj U) * frameCoeff ht f m) *
      X.ringCatSheaf.obj.map f (a : X.ringCatSheaf.obj.obj U) = frameCoeff ht f m := by
    rw [mul_right_comm, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [hh, frameCoeff_smul]

private noncomputable def dualSection {M : X.Modules} {U : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) : (dual M).val.obj U :=
  (associatedUnit (dualPresheaf M)).app U (rawDualFrame h)

private theorem dualSection_isFrame {M : X.Modules} {U : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) : IsFrame (dual M).val (dualSection h) :=
  associatedUnit_frame (rawDualFrame_isFrame h)

private theorem dualSection_restrict {M : X.Modules} {U V : X.Opensᵒᵖ}
    {s : M.val.obj U} (h : IsFrame M.val s) (f : U ⟶ V) :
    (dual M).val.restrictₛₗ f (dualSection h) = dualSection (frame_restrict h f) := by
  exact (PresheafOfModules.naturality_apply (associatedUnit (dualPresheaf M)) f
    (rawDualFrame h)).symm.trans
    (congrArg (fun a => (associatedUnit (dualPresheaf M)).app V a) (rawDualFrame_restrict h f))

private theorem dualSection_scale {M : X.Modules} {U : X.Opensᵒᵖ}
    {s t : M.val.obj U} (hs : IsFrame M.val s) (ht : IsFrame M.val t)
    (a : (X.ringCatSheaf.obj.obj U)ˣ) (h : s = (a : X.ringCatSheaf.obj.obj U) • t) :
    dualSection hs = (↑a⁻¹ : X.ringCatSheaf.obj.obj U) • dualSection ht := by
  exact (congrArg (fun b => (associatedUnit (dualPresheaf M)).app U b)
    (rawDualFrame_scale hs ht a h)).trans
    (((associatedUnit (dualPresheaf M)).app U).hom.map_smul _ _)

private noncomputable abbrev rawTensor (M N : X.Modules) : X.PresheafOfModules :=
  PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val

private noncomputable def tensorSection {M N : X.Modules} {U : X.Opensᵒᵖ}
    (s : M.val.obj U) (t : N.val.obj U) : (tensor M N).val.obj U :=
  (associatedUnit (rawTensor M N)).app U (s ⊗ₜ[X.ringCatSheaf.obj.obj U] t)

private theorem tensorSection_restrict {M N : X.Modules} {U V : X.Opensᵒᵖ}
    (s : M.val.obj U) (t : N.val.obj U) (f : U ⟶ V) :
    (tensor M N).val.restrictₛₗ f (tensorSection s t) =
      tensorSection (M := M) (N := N) (U := V) (M.val.restrictₛₗ f s) (N.val.restrictₛₗ f t) := by
  refine (PresheafOfModules.naturality_apply (associatedUnit (rawTensor M N)) f
    (s ⊗ₜ[X.ringCatSheaf.obj.obj U] t)).symm.trans ?_
  exact congrArg (fun a => (associatedUnit (rawTensor M N)).app V a)
    (PresheafOfModules.Monoidal.tensorObj_map_tmul (M₁ := M.val) (M₂ := N.val) f s t)

private theorem tensorSection_scale {M N : X.Modules} {U : X.Opensᵒᵖ}
    (s : M.val.obj U) (t : N.val.obj U) (a b : X.ringCatSheaf.obj.obj U) :
    tensorSection (M := M) (N := N) (U := U) (a • s) (b • t) = (a * b) • tensorSection s t := by
  let η := ((associatedUnit (rawTensor M N)).app U).hom
  change η ((a • s) ⊗ₜ[X.ringCatSheaf.obj.obj U] (b • t)) =
    (a * b) • η (s ⊗ₜ[X.ringCatSheaf.obj.obj U] t)
  exact (congrArg η (TensorProduct.smul_tmul_smul a b s t)).trans (η.map_smul _ _)

private theorem tensorSection_isFrame {M N : X.Modules} {U : X.Opensᵒᵖ}
    {s : M.val.obj U} {t : N.val.obj U} (hs : IsFrame M.val s) (ht : IsFrame N.val t) :
    IsFrame (tensor M N).val (tensorSection s t) := by
  apply associatedUnit_frame
  intro V f
  let R := X.ringCatSheaf.obj.obj V
  let e := (TensorProduct.congr (frameCoeff hs f) (frameCoeff ht f)).trans
    (TensorProduct.lid R R)
  have he (a : R) : e (a • (M.val.restrictₛₗ f s ⊗ₜ[R] N.val.restrictₛₗ f t)) = a := by
    rw [e.map_smul]
    change a * (frameCoeff hs f (M.val.restrictₛₗ f s) *
      frameCoeff ht f (N.val.restrictₛₗ f t)) = a
    rw [← one_smul R (M.val.restrictₛₗ f s), frameCoeff_apply_smul,
      ← one_smul R (N.val.restrictₛₗ f t), frameCoeff_apply_smul, one_mul, mul_one]
  change Function.Bijective (fun a : R => a •
    (rawTensor M N).restrictₛₗ f (s ⊗ₜ[X.ringCatSheaf.obj.obj U] t))
  rw [show (rawTensor M N).restrictₛₗ f (s ⊗ₜ[X.ringCatSheaf.obj.obj U] t) =
    M.val.restrictₛₗ f s ⊗ₜ[R] N.val.restrictₛₗ f t from
    PresheafOfModules.Monoidal.tensorObj_map_tmul (M₁ := M.val) (M₂ := N.val) f s t]
  exact ⟨fun a b h => (he a).symm.trans ((congrArg e h).trans (he b)),
    fun m => ⟨e m, e.injective (he (e m))⟩⟩

private theorem trivialOn_hartogs
    (H : ∀ V : X.Opensᵒᵖ, Function.Bijective (X.ringCatSheaf.obj.map (infRestr U V)))
    {M : X.Modules} {W : X.Opens} (e : M.over W ≅ (structureModule X).over W)
    (V : X.Opens) (hVW : V ≤ W) :
    Function.Bijective (M.val.map (infRestr U (op V))) := by
  let A : Over W := Over.mk (homOfLE hVW)
  let B : Over W := Over.mk (homOfLE (inf_le_left.trans hVW : V ⊓ U ≤ W))
  let f : op A ⟶ op B := (Over.homMk (homOfLE (inf_le_left : V ⊓ U ≤ V))
    (Subsingleton.elim _ _)).op
  apply bijective_of_commuting_equivalences
    (s := e.hom.val.app (op A)) (t := e.hom.val.app (op B))
    (g := X.ringCatSheaf.obj.map (infRestr U (op V)))
  · exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (X.ringCatSheaf.over W) (op A)).mapIso e).hom
  · exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (X.ringCatSheaf.over W) (op B)).mapIso e).hom
  · intro a
    exact PresheafOfModules.naturality_apply e.hom.val f a
  · exact H (op V)

set_option maxHeartbeats 800000 in
private theorem locallyTrivial_hartogs
    (H : ∀ V : X.Opensᵒᵖ, Function.Bijective (X.ringCatSheaf.obj.map (infRestr U V)))
    {M : X.Modules}
    (hM : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (M.over W ≅ (structureModule X).over W))
    (V : X.Opensᵒᵖ) :
    Function.Bijective (M.val.map (infRestr U V)) := by
  classical
  choose W hmem he using hM
  let A (v : V.unop) : X.Opens := V.unop ⊓ W v
  let i (v : V.unop) : A v ⟶ V.unop := homOfLE inf_le_left
  let j (v : V.unop) : A v ⊓ U ⟶ V.unop ⊓ U := homOfLE (inf_le_inf_right U inf_le_left)
  have hcov : V.unop ≤ ⨆ v, A v := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hmem x⟩
  have hcov' : V.unop ⊓ U ≤ ⨆ v, A v ⊓ U := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x, hx.1⟩, ⟨hx.1, hmem x⟩, hx.2⟩
  have hl (v : V.unop) (B : X.Opens) (hB : B ≤ A v) :
      Function.Bijective (M.val.map (infRestr U (op B))) :=
    trivialOn_hartogs U H (he v).some B (hB.trans inf_le_right)
  let S : TopCat.Sheaf Ab X.carrier := ⟨M.val.presheaf, M.isSheaf⟩
  constructor
  · intro a b hab
    apply S.eq_of_locally_eq' A V.unop i hcov a b
    intro v
    change M.val.map (i v).op a = M.val.map (i v).op b
    apply (hl v (A v) le_rfl).injective
    rw [← M.val.map_comp_apply, ← M.val.map_comp_apply]
    have hh : (i v).op ≫ infRestr U (op (A v)) = infRestr U V ≫ (j v).op :=
      Subsingleton.elim _ _
    rw [hh, M.val.map_comp_apply, M.val.map_comp_apply, hab]
  · intro s
    have ha' (v : V.unop) : ∃ a : M.val.obj (op (A v)),
        M.val.map (infRestr U (op (A v))) a = M.val.map (j v).op s :=
      (hl v (A v) le_rfl).surjective _
    choose a ha using ha'
    have hcompat : TopCat.Presheaf.IsCompatible S.obj A a := by
      intro v w
      let B := A v ⊓ A w
      let f : B ⟶ A v := homOfLE inf_le_left
      let g : B ⟶ A w := homOfLE inf_le_right
      let f' : B ⊓ U ⟶ A v ⊓ U := homOfLE (inf_le_inf_right U inf_le_left)
      let g' : B ⊓ U ⟶ A w ⊓ U := homOfLE (inf_le_inf_right U inf_le_right)
      change M.val.map f.op (a v) = M.val.map g.op (a w)
      apply (hl v B inf_le_left).injective
      rw [← M.val.map_comp_apply, ← M.val.map_comp_apply]
      have hf : f.op ≫ infRestr U (op B) = infRestr U (op (A v)) ≫ f'.op :=
        Subsingleton.elim _ _
      have hg : g.op ≫ infRestr U (op B) = infRestr U (op (A w)) ≫ g'.op :=
        Subsingleton.elim _ _
      rw [hf, hg, M.val.map_comp_apply, M.val.map_comp_apply, ha, ha]
      exact (M.val.map_comp_apply (j v).op f'.op s).symm.trans
        (M.val.map_comp_apply (j w).op g'.op s)
    obtain ⟨t, ht, _⟩ := S.existsUnique_gluing' A V.unop i hcov a hcompat
    refine ⟨t, S.eq_of_locally_eq' (fun v => A v ⊓ U) (V.unop ⊓ U) j hcov' _ _ ?_⟩
    intro v
    change M.val.map (j v).op (M.val.map (infRestr U V) t) = M.val.map (j v).op s
    have hh : infRestr U V ≫ (j v).op = (i v).op ≫ infRestr U (op (A v)) :=
      Subsingleton.elim _ _
    have htv : M.val.map (i v).op t = a v := ht v
    exact (M.val.map_comp_apply (infRestr U V) (j v).op t).symm.trans
      ((M.val.congr_map_apply hh t).trans
        ((M.val.map_comp_apply (i v).op (infRestr U (op (A v))) t).trans
          (by rw [htv, ha])))

private def alternatingSign {G : Type*} [CommGroup G] (j : ℕ) (a : G) : G :=
  if j % 2 = 0 then a else a⁻¹

private theorem alternatingSign_succ {G : Type*} [CommGroup G] (j : ℕ) (a : G) :
    alternatingSign (j + 1) a = (alternatingSign j a)⁻¹ := by
  by_cases hj : j % 2 = 0
  · have hs : (j + 1) % 2 ≠ 0 := by omega
    simp [alternatingSign, hj, hs]
  · have hs : (j + 1) % 2 = 0 := by omega
    simp [alternatingSign, hj, hs]

private theorem alternatingSign_mul {G : Type*} [CommGroup G] (j : ℕ) (a b : G) :
    alternatingSign j (a * b) = alternatingSign j a * alternatingSign j b := by
  by_cases hj : j % 2 = 0 <;> simp [alternatingSign, hj, mul_comm]

private theorem alternating_telescope {G : Type*} [CommGroup G] (a d : ℕ → G)
    (n : ℕ) (hd : ∀ j < n, d j = a (j + 1) * a j) :
    (∏ j ∈ Finset.range n, alternatingSign j (d j)) =
      a 0 * (alternatingSign n (a n))⁻¹ := by
  induction n with
  | zero => simp [alternatingSign]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)),
      hd n (Nat.lt_succ_self n), alternatingSign_mul, alternatingSign_succ, inv_inv]
    calc
      _ = a 0 * ((alternatingSign n (a n))⁻¹ *
          alternatingSign n (a n) * alternatingSign n (a (n + 1))) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel, one_mul]

private theorem alternating_telescope_closed {G : Type*} [CommGroup G] (a d : ℕ → G)
    (n : ℕ) (hd : ∀ j < n, d j = a (j + 1) * a j) (ha : a n = 1) :
    (∏ j ∈ Finset.range n, alternatingSign j (d j)) = a 0 := by
  rw [alternating_telescope a d n hd, ha]
  by_cases hn : n % 2 = 0 <;> simp [alternatingSign, hn]


private theorem frame_map_naturality {M N : X.Modules} {U V W : X.Opensᵒᵖ}
    {s : M.val.obj U} {t : N.val.obj U} (hs : IsFrame M.val s) (ht : IsFrame N.val t)
    (f : U ⟶ V) (g : V ⟶ W) (a : M.val.obj V) :
    N.val.restrictₛₗ g ((frameCoeff hs f a) • N.val.restrictₛₗ f t) =
      frameCoeff hs (f ≫ g) (M.val.restrictₛₗ g a) • N.val.restrictₛₗ (f ≫ g) t := by
  rw [map_smulₛₗ, frameCoeff_naturality, restrict_comp]

private theorem frame_map_agree {M N : X.Modules} {U V W : X.Opensᵒᵖ}
    {s : M.val.obj U} {t : N.val.obj U} {s' : M.val.obj V} {t' : N.val.obj V}
    (hs : IsFrame M.val s) (hs' : IsFrame M.val s')
    (f : U ⟶ W) (g : V ⟶ W) (c : X.ringCatSheaf.obj.obj W)
    (eM : M.val.restrictₛₗ f s = c • M.val.restrictₛₗ g s')
    (eN : N.val.restrictₛₗ f t = c • N.val.restrictₛₗ g t')
    (a : M.val.obj W) :
    frameCoeff hs f a • N.val.restrictₛₗ f t =
      frameCoeff hs' g a • N.val.restrictₛₗ g t' := by
  have h : frameCoeff hs f a * c = frameCoeff hs' g a := by
    apply (hs' W g).injective
    change (frameCoeff hs f a * c) • M.val.restrictₛₗ g s' =
      frameCoeff hs' g a • M.val.restrictₛₗ g s'
    rw [← smul_smul, ← eM, frameCoeff_smul, frameCoeff_smul]
  rw [eN, smul_smul, h]

private noncomputable def frameLinearEquiv {M N : X.Modules} {U V : X.Opensᵒᵖ}
    {s : M.val.obj U} {t : N.val.obj U} (hs : IsFrame M.val s) (ht : IsFrame N.val t)
    (f : U ⟶ V) :
    M.val.obj V ≃ₗ[X.ringCatSheaf.obj.obj V] N.val.obj V :=
  (frameCoeff hs f).trans (frameCoeff ht f).symm

private theorem frameLinearEquiv_apply {M N : X.Modules} {U V : X.Opensᵒᵖ}
    {s : M.val.obj U} {t : N.val.obj U} (hs : IsFrame M.val s) (ht : IsFrame N.val t)
    (f : U ⟶ V) (a : M.val.obj V) :
    frameLinearEquiv hs ht f a = frameCoeff hs f a • N.val.restrictₛₗ f t := rfl

set_option maxHeartbeats 1600000 in
private noncomputable def glueChartIsomorphisms {M N : X.Modules} {I : Type u}
    (A : I → X.Opens) (U : X.Opens)
    (hcover : U ≤ ⨆ i, A i)
    (e : ∀ (i : I) {V : X.Opensᵒᵖ}, (op (A i) ⟶ V) →
      M.val.obj V ≃ₗ[X.ringCatSheaf.obj.obj V] N.val.obj V)
    (hres : ∀ (i : I) {V W : X.Opensᵒᵖ} (f : op (A i) ⟶ V) (g : V ⟶ W)
      (a : M.val.obj V), N.val.restrictₛₗ g (e i f a) = e i (f ≫ g) (M.val.restrictₛₗ g a))
    (hagree : ∀ (i j : I) {V : X.Opensᵒᵖ} (f : op (A i) ⟶ V) (g : op (A j) ⟶ V)
      (a : M.val.obj V), e i f a = e j g a) :
    (M.over U).val ≅ (N.over U).val := by
  classical
  let S : TopCat.Sheaf Ab X.carrier := ⟨N.val.presheaf, N.isSheaf⟩
  let B (V : X.Opensᵒᵖ) (i : I) : X.Opens := V.unop ⊓ A i
  let b (V : X.Opensᵒᵖ) (i : I) : V ⟶ op (B V i) := (homOfLE inf_le_left).op
  let d (V : X.Opensᵒᵖ) (i : I) : op (A i) ⟶ op (B V i) := (homOfLE inf_le_right).op
  have cov (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) : V.unop ≤ ⨆ i, B V i := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover (hV hx))
    exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  let loc (V : X.Opensᵒᵖ) (a : M.val.obj V) (i : I) : N.val.obj (op (B V i)) :=
    e i (d V i) (M.val.restrictₛₗ (b V i) a)
  have compat (V : X.Opensᵒᵖ) (a : M.val.obj V) :
      TopCat.Presheaf.IsCompatible S.obj (B V) (loc V a) := by
    intro i j
    let W : X.Opensᵒᵖ := op (B V i ⊓ B V j)
    let f : op (B V i) ⟶ W := (homOfLE inf_le_left).op
    let g : op (B V j) ⟶ W := (homOfLE inf_le_right).op
    change N.val.restrictₛₗ f (loc V a i) = N.val.restrictₛₗ g (loc V a j)
    dsimp only [loc]
    rw [hres, hres, ← restrict_comp, ← restrict_comp]
    rw [restrict_congr M.val (Subsingleton.elim (b V i ≫ f) (b V j ≫ g))]
    exact hagree i j _ _ _
  have hex (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) (a : M.val.obj V) :
      ∃ t : N.val.obj V, ∀ i, N.val.restrictₛₗ (b V i) t = loc V a i := by
    obtain ⟨t, ht, _⟩ := S.existsUnique_gluing' (B V) V.unop (fun i => (b V i).unop)
      (cov V hV) (loc V a) (compat V a)
    exact ⟨t, ht⟩
  let T (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) (a : M.val.obj V) := (hex V hV a).choose
  have hT (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) (a : M.val.obj V) (i : I) :
      N.val.restrictₛₗ (b V i) (T V hV a) = loc V a i := (hex V hV a).choose_spec i
  have uniq (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) (x y : N.val.obj V)
      (h : ∀ i, N.val.restrictₛₗ (b V i) x = N.val.restrictₛₗ (b V i) y) : x = y :=
    S.eq_of_locally_eq' (B V) V.unop (fun i => (b V i).unop) (cov V hV) x y h
  have hlocal (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) (a : M.val.obj V) (i : I)
      {W : X.Opensᵒᵖ} (f : V ⟶ W) (g : op (A i) ⟶ W) :
      N.val.restrictₛₗ f (T V hV a) = e i g (M.val.restrictₛₗ f a) := by
    let t : op (B V i) ⟶ W := (homOfLE (le_inf f.unop.le g.unop.le)).op
    have hb : b V i ≫ t = f := Subsingleton.elim _ _
    have hd : d V i ≫ t = g := Subsingleton.elim _ _
    rw [← hb, restrict_comp, hT V hV a i]
    dsimp only [loc]
    rw [hres, ← restrict_comp, hd]
  let L (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) :
      M.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] N.val.obj V :=
    { toFun := T V hV
      map_add' := by
        intro x y
        apply uniq V hV
        intro i
        change N.val.restrictₛₗ (b V i) (T V hV (x + y)) =
          N.val.restrictₛₗ (b V i) (T V hV x + T V hV y)
        rw [_root_.map_add, hT V hV (x + y) i, hT V hV x i, hT V hV y i]
        simp only [loc, _root_.map_add]
      map_smul' := by
        intro c x
        apply uniq V hV
        intro i
        change N.val.restrictₛₗ (b V i) (T V hV (c • x)) =
          N.val.restrictₛₗ (b V i) (c • T V hV x)
        rw [map_smulₛₗ, hT V hV (c • x) i, hT V hV x i]
        dsimp only [loc]
        exact (congrArg (e i (d V i)) ((M.val.restrictₛₗ (b V i)).map_smulₛₗ c x)).trans
          ((e i (d V i)).map_smul _ _) }
  let S' : TopCat.Sheaf Ab X.carrier := ⟨M.val.presheaf, M.isSheaf⟩
  have hbij (V : X.Opensᵒᵖ) (hV : V.unop ≤ U) : Function.Bijective (L V hV) := by
    constructor
    · intro a b' hab
      apply S'.eq_of_locally_eq' (B V) V.unop (fun i => (b V i).unop) (cov V hV) a b'
      intro i
      change M.val.restrictₛₗ (b V i) a = M.val.restrictₛₗ (b V i) b'
      exact (e i (d V i)).injective ((hT V hV a i).symm.trans
        ((congrArg (N.val.restrictₛₗ (b V i)) hab).trans (hT V hV b' i)))
    · intro y
      let a (i : I) : M.val.obj (op (B V i)) :=
        (e i (d V i)).symm (N.val.restrictₛₗ (b V i) y)
      have ha (i : I) : e i (d V i) (a i) = N.val.restrictₛₗ (b V i) y :=
        (e i (d V i)).apply_symm_apply _
      have hag : TopCat.Presheaf.IsCompatible S'.obj (B V) a := by
        intro i j
        let W : X.Opensᵒᵖ := op (B V i ⊓ B V j)
        let f : op (B V i) ⟶ W := (homOfLE inf_le_left).op
        let g : op (B V j) ⟶ W := (homOfLE inf_le_right).op
        change M.val.restrictₛₗ f (a i) = M.val.restrictₛₗ g (a j)
        apply (e i (d V i ≫ f)).injective
        rw [hagree i j (d V i ≫ f) (d V j ≫ g) (M.val.restrictₛₗ g (a j)),
          ← hres, ← hres, ha, ha, ← restrict_comp, ← restrict_comp]
        exact restrict_congr N.val (Subsingleton.elim _ _) _
      obtain ⟨x, hx, _⟩ := S'.existsUnique_gluing' (B V) V.unop (fun i => (b V i).unop)
        (cov V hV) a hag
      refine ⟨x, uniq V hV _ _ (fun i => ?_)⟩
      change N.val.restrictₛₗ (b V i) (T V hV x) = _
      exact (hT V hV x i).trans ((congrArg (e i (d V i)) (hx i)).trans (ha i))
  refine PresheafOfModules.isoMk (fun V =>
    (LinearEquiv.ofBijective (L (op V.unop.left) V.unop.hom.le)
      (hbij (op V.unop.left) V.unop.hom.le)).toModuleIso) ?_
  · intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let V' : X.Opensᵒᵖ := op V.unop.left
    let W' : X.Opensᵒᵖ := op W.unop.left
    let g : V' ⟶ W' := (Over.forget U).op.map f
    change T W' W.unop.hom.le (M.val.restrictₛₗ g x) =
      N.val.restrictₛₗ g (T V' V.unop.hom.le x)
    apply uniq W' W.unop.hom.le
    intro i
    rw [hT W' W.unop.hom.le (M.val.restrictₛₗ g x) i, ← restrict_comp, hlocal V' V.unop.hom.le x i (g ≫ b W' i) (d W' i)]
    exact congrArg (e i (d W' i)) (restrict_comp M.val g (b W' i) x).symm

private structure CompatibleBasis (M : X.Modules) (n : ℕ) (U : X.Opensᵒᵖ) where
  basis (V : X.Opensᵒᵖ) (f : U ⟶ V) :
    Module.Basis (Fin n) (X.ringCatSheaf.obj.obj V) (M.val.obj V)
  compatible (V W : X.Opensᵒᵖ) (f : U ⟶ V) (g : V ⟶ W) (i : Fin n) :
    M.val.restrictₛₗ g (basis V f i) = basis W (f ≫ g) i

private structure ModuleFrame (M : X.Modules) (U : X.Opensᵒᵖ) where
  sectionVal : M.val.obj U
  isFrame : IsFrame M.val sectionVal

private noncomputable def CompatibleBasis.exteriorFrame {M : X.Modules} {n : ℕ}
    {U : X.Opensᵒᵖ} (b : CompatibleBasis M n U) : ModuleFrame (exterior M n) U :=
  ⟨exteriorSection M n (b.basis U (𝟙 U)),
    exteriorSection_frame M n _ (fun V f => ⟨b.basis V (𝟙 U ≫ f),
      fun i => (b.compatible U V (𝟙 U) f i).symm⟩)⟩

private noncomputable def ModuleFrame.dualFrame {M : X.Modules} {U : X.Opensᵒᵖ}
    (s : ModuleFrame M U) : ModuleFrame (dual M) U :=
  ⟨dualSection s.isFrame, dualSection_isFrame s.isFrame⟩

private noncomputable def ModuleFrame.tensorFrame {M N : X.Modules} {U : X.Opensᵒᵖ}
    (s : ModuleFrame M U) (t : ModuleFrame N U) : ModuleFrame (tensor M N) U :=
  ⟨tensorSection s.sectionVal t.sectionVal, tensorSection_isFrame s.isFrame t.isFrame⟩

private noncomputable def unitFrame (U : X.Opensᵒᵖ) : ModuleFrame (structureModule X) U := by
  refine ⟨(1 : X.ringCatSheaf.obj.obj U), ?_⟩
  intro V f
  change Function.Bijective (fun c : X.ringCatSheaf.obj.obj V =>
    c * (X.ringCatSheaf.obj.map f).hom (1 : X.ringCatSheaf.obj.obj U))
  simp only [map_one, mul_one]
  exact ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩

private noncomputable def signedFrame {M : X.Modules} {U : X.Opensᵒᵖ}
    (P : Prop) [d : Decidable P] (s : ModuleFrame M U) :
    ModuleFrame (if P then M else dual M) U :=
  match d with
  | .isTrue _ => s
  | .isFalse _ => s.dualFrame

private noncomputable def resolutionFrame (E : ℕ → X.Modules) (ranks : ℕ → ℕ)
    {U : X.Opensᵒᵖ} {n : ℕ} (b : ∀ j < n, CompatibleBasis (E j) (ranks j) U) :
    ∀ m ≤ n, ModuleFrame (resolutionDet E ranks m) U
  | 0, _ => unitFrame U
  | j + 1, hj =>
    (resolutionFrame E ranks b j (Nat.le_of_succ_le hj)).tensorFrame
      (signedFrame (j % 2 = 0) (b j (Nat.lt_of_succ_le hj)).exteriorFrame)

private theorem exteriorFrame_restrict {M : X.Modules} {n : ℕ} {U V : X.Opensᵒᵖ}
    (b : CompatibleBasis M n U) (f : U ⟶ V) :
    (exterior M n).val.restrictₛₗ f b.exteriorFrame.sectionVal =
      exteriorSection M n (b.basis V f) := by
  change (exterior M n).val.map f (exteriorSection M n (b.basis U (𝟙 U))) = _
  rw [exteriorSection_restrict]
  congr 1
  funext i
  change M.val.restrictₛₗ f (b.basis U (𝟙 U) i) = b.basis V f i
  simpa only [Category.id_comp] using b.compatible U V (𝟙 U) f i

private noncomputable def exteriorFrame_transition {M : X.Modules} {n : ℕ}
    {U U' V : X.Opensᵒᵖ} (b : CompatibleBasis M n U) (b' : CompatibleBasis M n U')
    (f : U ⟶ V) (g : U' ⟶ V) : (X.ringCatSheaf.obj.obj V)ˣ :=
  ((b'.basis V g).isUnit_det (b.basis V f)).unit

private theorem exteriorFrame_scale {M : X.Modules} {n : ℕ} {U U' V : X.Opensᵒᵖ}
    (b : CompatibleBasis M n U) (b' : CompatibleBasis M n U')
    (f : U ⟶ V) (g : U' ⟶ V) :
    (exterior M n).val.restrictₛₗ f b.exteriorFrame.sectionVal =
      (exteriorFrame_transition b b' f g : X.ringCatSheaf.obj.obj V) •
        (exterior M n).val.restrictₛₗ g b'.exteriorFrame.sectionVal := by
  rw [exteriorFrame_restrict, exteriorFrame_restrict]
  exact exteriorSection_change M n (b'.basis V g) (b.basis V f)

private theorem dualFrame_scale_restrict {M : X.Modules} {U U' V : X.Opensᵒᵖ}
    (s : ModuleFrame M U) (t : ModuleFrame M U') (f : U ⟶ V) (g : U' ⟶ V)
    (a : (X.ringCatSheaf.obj.obj V)ˣ)
    (h : M.val.restrictₛₗ f s.sectionVal =
      (a : X.ringCatSheaf.obj.obj V) • M.val.restrictₛₗ g t.sectionVal) :
    (dual M).val.restrictₛₗ f s.dualFrame.sectionVal =
      (↑a⁻¹ : X.ringCatSheaf.obj.obj V) • (dual M).val.restrictₛₗ g t.dualFrame.sectionVal := by
  change (dual M).val.restrictₛₗ f (dualSection s.isFrame) =
    _ • (dual M).val.restrictₛₗ g (dualSection t.isFrame)
  rw [dualSection_restrict, dualSection_restrict]
  exact dualSection_scale _ _ a h

private theorem signedFrame_scale_restrict {M : X.Modules} {U U' V : X.Opensᵒᵖ}
    (P : Prop) [d : Decidable P] (s : ModuleFrame M U) (t : ModuleFrame M U')
    (f : U ⟶ V) (g : U' ⟶ V) (a : (X.ringCatSheaf.obj.obj V)ˣ)
    (h : M.val.restrictₛₗ f s.sectionVal =
      (a : X.ringCatSheaf.obj.obj V) • M.val.restrictₛₗ g t.sectionVal) :
    (if P then M else dual M).val.restrictₛₗ f (signedFrame P s).sectionVal =
      (↑(if P then a else a⁻¹) : X.ringCatSheaf.obj.obj V) •
      (if P then M else dual M).val.restrictₛₗ g (signedFrame P t).sectionVal := by
  cases d
  · exact dualFrame_scale_restrict s t f g a h
  · exact h

private theorem tensorFrame_scale_restrict {M N : X.Modules} {U U' V : X.Opensᵒᵖ}
    (s : ModuleFrame M U) (t : ModuleFrame M U') (f : U ⟶ V) (g : U' ⟶ V)
    (s' : ModuleFrame N U) (t' : ModuleFrame N U')
    (a b : X.ringCatSheaf.obj.obj V)
    (h : M.val.restrictₛₗ f s.sectionVal = a • M.val.restrictₛₗ g t.sectionVal)
    (h' : N.val.restrictₛₗ f s'.sectionVal = b • N.val.restrictₛₗ g t'.sectionVal) :
    (tensor M N).val.restrictₛₗ f (s.tensorFrame s').sectionVal =
      (a * b) • (tensor M N).val.restrictₛₗ g (t.tensorFrame t').sectionVal := by
  change (tensor M N).val.restrictₛₗ f (tensorSection s.sectionVal s'.sectionVal) =
    (a * b) • (tensor M N).val.restrictₛₗ g (tensorSection t.sectionVal t'.sectionVal)
  rw [tensorSection_restrict, tensorSection_restrict, h, h']
  exact tensorSection_scale _ _ _ _

private noncomputable def chartTransition (E : ℕ → X.Modules) (ranks : ℕ → ℕ)
    {U U' V : X.Opensᵒᵖ} {n : ℕ}
    (b : ∀ j < n, CompatibleBasis (E j) (ranks j) U)
    (b' : ∀ j < n, CompatibleBasis (E j) (ranks j) U') (f : U ⟶ V) (g : U' ⟶ V)
    (j : ℕ) : (X.ringCatSheaf.obj.obj V)ˣ :=
  if h : j < n then exteriorFrame_transition (b j h) (b' j h) f g else 1

set_option maxHeartbeats 1400000 in
private theorem resolutionFrame_scale (E : ℕ → X.Modules) (ranks : ℕ → ℕ)
    {U U' V : X.Opensᵒᵖ} {n : ℕ}
    (b : ∀ j < n, CompatibleBasis (E j) (ranks j) U)
    (b' : ∀ j < n, CompatibleBasis (E j) (ranks j) U') (f : U ⟶ V) (g : U' ⟶ V)
    (m : ℕ) (hm : m ≤ n) :
    (resolutionDet E ranks m).val.restrictₛₗ f (resolutionFrame E ranks b m hm).sectionVal =
      (↑(∏ j ∈ Finset.range m, alternatingSign j (chartTransition E ranks b b' f g j)) :
        X.ringCatSheaf.obj.obj V) •
        (resolutionDet E ranks m).val.restrictₛₗ g (resolutionFrame E ranks b' m hm).sectionVal := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Units.val_one, one_smul]
    change (X.ringCatSheaf.obj.map f).hom 1 = (X.ringCatSheaf.obj.map g).hom 1
    rw [map_one, map_one]
  | succ j ih =>
    let d := exteriorFrame_transition (b j (Nat.lt_of_succ_le hm))
      (b' j (Nat.lt_of_succ_le hm)) f g
    have hD : chartTransition E ranks b b' f g j = d := dif_pos (Nat.lt_of_succ_le hm)
    have hE := exteriorFrame_scale (b j (Nat.lt_of_succ_le hm)) (b' j (Nat.lt_of_succ_le hm)) f g
    rw [Finset.prod_range_succ, hD, Units.val_mul]
    exact tensorFrame_scale_restrict _ _ f g _ _ _ _ (ih (Nat.le_of_succ_le hm))
      (signedFrame_scale_restrict (j % 2 = 0) _ _ f g d hE)

private structure ResolutionChart (E K : ℕ → X.Modules) (ranks kr : ℕ → ℕ) (n : ℕ)
    (ι : ∀ j < n, Fin (kr (j + 1)) ⊕ Fin (kr j) ≃ Fin (ranks j))
    (incl : ∀ j, K (j + 1) ⟶ E j) (proj : ∀ j, E j ⟶ K j) (U : X.Opensᵒᵖ) where
  cycleBasis (j : ℕ) (hj : j ≤ n) : CompatibleBasis (K j) (kr j) U
  termBasis (j : ℕ) (hj : j < n) : CompatibleBasis (E j) (ranks j) U
  split (j : ℕ) (hj : j < n) (V : X.Opensᵒᵖ) (f : U ⟶ V) :
    ((K (j + 1)).val.obj V × (K j).val.obj V) ≃ₗ[X.ringCatSheaf.obj.obj V] (E j).val.obj V
  split_incl (j : ℕ) (hj : j < n) (V : X.Opensᵒᵖ) (f : U ⟶ V) (x : (K (j + 1)).val.obj V) :
    split j hj V f (x, 0) = (incl j).val.app V x
  split_proj (j : ℕ) (hj : j < n) (V : X.Opensᵒᵖ) (f : U ⟶ V)
      (v : (K (j + 1)).val.obj V × (K j).val.obj V) :
    (proj j).val.app V (split j hj V f v) = v.2
  split_basis (j : ℕ) (hj : j < n) (V : X.Opensᵒᵖ) (f : U ⟶ V) :
    (termBasis j hj).basis V f =
      splitBasis ((cycleBasis (j + 1) (Nat.succ_le_of_lt hj)).basis V f)
        ((cycleBasis j (Nat.le_of_lt hj)).basis V f) (split j hj V f) (ι j hj)

private theorem chart_frame_scale {E K : ℕ → X.Modules} {ranks kr : ℕ → ℕ} {n : ℕ}
    {ι : ∀ j < n, Fin (kr (j + 1)) ⊕ Fin (kr j) ≃ Fin (ranks j)}
    {incl : ∀ j, K (j + 1) ⟶ E j} {proj : ∀ j, E j ⟶ K j} (hz : kr n = 0)
    {U U' V : X.Opensᵒᵖ} (c : ResolutionChart E K ranks kr n ι incl proj U)
    (c' : ResolutionChart E K ranks kr n ι incl proj U') (f : U ⟶ V) (g : U' ⟶ V) :
    (resolutionDet E ranks n).val.restrictₛₗ f
      (resolutionFrame E ranks c.termBasis n le_rfl).sectionVal =
      (exteriorFrame_transition (c.cycleBasis 0 (Nat.zero_le _)) (c'.cycleBasis 0 (Nat.zero_le _))
        f g : X.ringCatSheaf.obj.obj V) •
        (resolutionDet E ranks n).val.restrictₛₗ g
          (resolutionFrame E ranks c'.termBasis n le_rfl).sectionVal := by
  classical
  let a (j : ℕ) : (X.ringCatSheaf.obj.obj V)ˣ :=
    if hj : j ≤ n then exteriorFrame_transition (c.cycleBasis j hj) (c'.cycleBasis j hj) f g else 1
  let d := chartTransition E ranks c.termBasis c'.termBasis f g
  have hmul (j : ℕ) (hj : j < n) : d j = a (j + 1) * a j := by
    apply Units.ext
    dsimp only [d, a, chartTransition]
    rw [dif_pos hj, dif_pos (Nat.succ_le_of_lt hj), dif_pos (Nat.le_of_lt hj), Units.val_mul]
    change ((c'.termBasis j hj).basis V g).det ((c.termBasis j hj).basis V f) = _
    rw [c.split_basis, c'.split_basis]
    refine splitBasis_det _ _ _ _ _ _ _ ?_ ?_
    · intro x
      rw [c.split_incl, c'.split_incl]
    · intro v
      have h := c'.split_proj j hj V g ((c'.split j hj V g).symm (c.split j hj V f v))
      rw [LinearEquiv.apply_symm_apply, c.split_proj] at h
      exact h.symm
  have hlast : a n = 1 := by
    apply Units.ext
    change (↑(if h : n ≤ n then exteriorFrame_transition (c.cycleBasis n h)
      (c'.cycleBasis n h) f g else 1) : X.ringCatSheaf.obj.obj V) = 1
    rw [dif_pos le_rfl]
    change ((c'.cycleBasis n le_rfl).basis V g).det ((c.cycleBasis n le_rfl).basis V f) = 1
    haveI : IsEmpty (Fin (kr n)) := hz.symm ▸ Fin.isEmpty
    simp
  have he := alternating_telescope_closed a d n hmul hlast
  rw [resolutionFrame_scale, he]
  simp only [a, dif_pos (Nat.zero_le n)]

private noncomputable def overlapDetIso {E K : ℕ → X.Modules} {ranks kr : ℕ → ℕ} {n : ℕ}
    {ι : ∀ j < n, Fin (kr (j + 1)) ⊕ Fin (kr j) ≃ Fin (ranks j)}
    {incl : ∀ j, K (j + 1) ⟶ E j} {proj : ∀ j, E j ⟶ K j} (hz : kr n = 0)
    {I : Type u} (A : I → X.Opens) (U : X.Opens) (hcover : U ≤ ⨆ i, A i)
    (c : ∀ i, ResolutionChart E K ranks kr n ι incl proj (op (A i))) :
    (dual (dual (exterior (K 0) (kr 0)))).over U ≅ (resolutionDet E ranks n).over U := by
  let s (i : I) := ((c i).cycleBasis 0 (Nat.zero_le _)).exteriorFrame.dualFrame.dualFrame
  let t (i : I) := resolutionFrame E ranks (c i).termBasis n le_rfl
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine glueChartIsomorphisms A U hcover (fun i _ f => frameLinearEquiv (s i).isFrame (t i).isFrame f)
    (fun i _ _ f g a => frame_map_naturality (s i).isFrame (t i).isFrame f g a) ?_
  intro i j V f g a
  let d := exteriorFrame_transition ((c i).cycleBasis 0 (Nat.zero_le _))
    ((c j).cycleBasis 0 (Nat.zero_le _)) f g
  have h₁ := exteriorFrame_scale ((c i).cycleBasis 0 (Nat.zero_le _))
    ((c j).cycleBasis 0 (Nat.zero_le _)) f g
  have h₂ := dualFrame_scale_restrict _ _ f g d h₁
  have h₃ := dualFrame_scale_restrict _ _ f g d⁻¹ h₂
  rw [inv_inv] at h₃
  exact frame_map_agree (s i).isFrame (s j).isFrame f g (d : X.ringCatSheaf.obj.obj V)
    h₃ (chart_frame_scale hz (c i) (c j) f g) a

private noncomputable def moduleIsoLinearEquiv {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (e : M ≅ N) : M ≃ₗ[R] N :=
  LinearEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)

private noncomputable def cofanBasis {R : Type u} [CommRing R] {I : Type u}
    (M : ModuleCat.{u} R)
    (g : ∀ _ : I, ModuleCat.of R R ⟶ M)
    (h : IsColimit (Cofan.mk M g)) : Module.Basis I R M :=
  (Finsupp.basisSingleOne : Module.Basis I R (I →₀ R)).map
    (moduleIsoLinearEquiv ((ModuleCat.finsuppCoconeIsColimit R R I).coconePointUniqueUpToIso h))

private theorem cofanBasis_apply {R : Type u} [CommRing R] {I : Type u}
    (M : ModuleCat.{u} R) (g : ∀ _ : I, ModuleCat.of R R ⟶ M)
    (h : IsColimit (Cofan.mk M g)) (i : I) :
    cofanBasis M g h i = g i (1 : R) := by
  classical
  exact CategoryTheory.congr_fun
    (IsColimit.comp_coconePointUniqueUpToIso_hom (ModuleCat.finsuppCoconeIsColimit R R I) h ⟨i⟩)
    (1 : R)

private noncomputable def evaluatedFreeBasis {U : X.Opens} (n : ℕ)
    (V : (Over U)ᵒᵖ) :
    Module.Basis (ULift.{u} (Fin n)) ((X.ringCatSheaf.over U).obj.obj V)
      ((SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin n))).val.obj V) := by
  classical
  letI : CommRing ((X.ringCatSheaf.over U).obj.obj V) :=
    inferInstanceAs (CommRing (X.ringCatSheaf.obj.obj (op V.unop.left)))
  let E := SheafOfModules.evaluation (X.ringCatSheaf.over U) V
  let I := ULift.{u} (Fin n)
  letI : E.Additive := ⟨rfl⟩
  let c := SheafOfModules.freeCofan (R := X.ringCatSheaf.over U) I
  let h := isColimitOfPreserves E (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf.over U) I)
  exact cofanBasis (E.obj c.pt) (fun i => E.map (c.inj i)) h

private theorem evaluatedFreeBasis_apply {U : X.Opens} (n : ℕ) (V : (Over U)ᵒᵖ)
    (i : ULift.{u} (Fin n)) :
    evaluatedFreeBasis n V i = (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) i).val.app V (1 : X.ringCatSheaf.obj.obj (op V.unop.left)) := by
  unfold evaluatedFreeBasis
  exact cofanBasis_apply (R := X.ringCatSheaf.obj.obj (op V.unop.left)) _ _ _ i

private noncomputable def localBasis {M : X.Modules} {n : ℕ} {U : X.Opens}
    (e : M.over U ≅ SheafOfModules.free (ULift.{u} (Fin n)))
    {V : X.Opensᵒᵖ} (f : op U ⟶ V) :
    Module.Basis (Fin n) (X.ringCatSheaf.obj.obj V) (M.val.obj V) := by
  let W : (Over U)ᵒᵖ := op (Over.mk f.unop)
  exact (((evaluatedFreeBasis n W).map
    (moduleIsoLinearEquiv
      ((SheafOfModules.evaluation _ W).mapIso e.symm))).reindex Equiv.ulift)

private theorem localBasis_restrict {M : X.Modules} {n : ℕ} {U : X.Opens}
    (e : M.over U ≅ SheafOfModules.free (ULift.{u} (Fin n)))
    {V W : X.Opensᵒᵖ} (f : op U ⟶ V) (g : V ⟶ W) (i : Fin n) :
    M.val.restrictₛₗ g (localBasis e f i) = localBasis e (f ≫ g) i := by
  let V' : (Over U)ᵒᵖ := op (Over.mk f.unop)
  let W' : (Over U)ᵒᵖ := op (Over.mk (f ≫ g).unop)
  let g' : V' ⟶ W' := (Over.homMk g.unop (Subsingleton.elim _ _)).op
  let η := (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) (ULift.up i) ≫ e.inv).val
  have hv : localBasis e f i = η.app V' (1 : X.ringCatSheaf.obj.obj V) := by
    let ev := SheafOfModules.evaluation (X.ringCatSheaf.over U) V'
    let q := evaluatedFreeBasis n V'
    let l := moduleIsoLinearEquiv (ev.mapIso e.symm)
    have he := (q.map l).reindex_apply Equiv.ulift i
    refine he.trans ?_
    exact congrArg l (evaluatedFreeBasis_apply n V' (ULift.up i))
  have hw : localBasis e (f ≫ g) i = η.app W' (1 : X.ringCatSheaf.obj.obj W) := by
    let ev := SheafOfModules.evaluation (X.ringCatSheaf.over U) W'
    let q := evaluatedFreeBasis n W'
    let l := moduleIsoLinearEquiv (ev.mapIso e.symm)
    have he := (q.map l).reindex_apply Equiv.ulift i
    refine he.trans ?_
    exact congrArg l (evaluatedFreeBasis_apply n W' (ULift.up i))
  rw [hv, hw]
  exact (PresheafOfModules.naturality_apply η g' (1 : X.ringCatSheaf.obj.obj V)).symm.trans
    (congrArg (η.app W') (map_one (X.ringCatSheaf.obj.map g).hom))

private noncomputable def compatibleBasisOfFree {M : X.Modules} {n : ℕ} {U : X.Opens}
    (e : M.over U ≅ SheafOfModules.free (ULift.{u} (Fin n))) :
    CompatibleBasis M n (op U) :=
  ⟨fun _ f => localBasis e f, fun _ _ f g i => localBasis_restrict e f g i⟩

private noncomputable def CompatibleBasis.restrict {M : X.Modules} {n : ℕ}
    {U V : X.Opensᵒᵖ} (b : CompatibleBasis M n U) (f : U ⟶ V) : CompatibleBasis M n V :=
  ⟨fun W g => b.basis W (f ≫ g), fun W W' g h i => by
    simpa only [Category.assoc] using b.compatible W W' (f ≫ g) h i⟩

private theorem hasFrames_resolutionDet (E : ℕ → X.Modules) (ranks : ℕ → ℕ) (n : ℕ)
    (hFree : ∀ j < n, HasLocalRank (E j) (ranks j)) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧
      Nonempty ((resolutionDet E ranks n).over W ≅ (structureModule X).over W) := by
  classical
  have h (i : Fin n) := hFree i i.isLt x
  choose A hx he using h
  let W := ⨅ i, A i
  have hw : x ∈ W := by
    change x ∈ (↑(⨅ i, A i) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  let b (j : ℕ) (hj : j < n) : CompatibleBasis (E j) (ranks j) (op W) :=
    (compatibleBasisOfFree (he ⟨j, hj⟩).some).restrict
      (homOfLE (iInf_le A (⟨j, hj⟩ : Fin n))).op
  let f := resolutionFrame E ranks b n le_rfl
  exact ⟨W, hw, ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso
    (frameIso f.isFrame).symm⟩⟩


set_option maxHeartbeats 500000 in
private noncomputable def basisLift {E K : X.Modules} {q : ℕ} {U : X.Opensᵒᵖ}
    (b : CompatibleBasis K q U) (x : Fin q → E.val.obj U)
    (V : X.Opensᵒᵖ) (f : U ⟶ V) :
    K.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V :=
  (b.basis V f).constr ℕ (fun i => E.val.restrictₛₗ f (x i))

set_option maxHeartbeats 500000 in
private theorem basisLift_apply {E K : X.Modules} {q : ℕ} {U : X.Opensᵒᵖ}
    (b : CompatibleBasis K q U) (x : Fin q → E.val.obj U)
    (V : X.Opensᵒᵖ) (f : U ⟶ V) (i : Fin q) :
    basisLift b x V f (b.basis V f i) = E.val.restrictₛₗ f (x i) :=
  Module.Basis.constr_basis _ _ _ _

set_option maxHeartbeats 500000 in
private theorem basisLift_naturality {E K : X.Modules} {q : ℕ} {U V W : X.Opensᵒᵖ}
    (b : CompatibleBasis K q U) (x : Fin q → E.val.obj U) (f : U ⟶ V) (g : V ⟶ W)
    (k : K.val.obj V) :
    E.val.restrictₛₗ g (basisLift b x V f k) =
      basisLift b x W (f ≫ g) (K.val.restrictₛₗ g k) := by
  let a := (E.val.restrictₛₗ g).comp (basisLift b x V f)
  let c := (basisLift b x W (f ≫ g)).comp (K.val.restrictₛₗ g)
  change a k = c k
  apply DFunLike.congr_fun
  apply (b.basis V f).ext
  intro i
  change E.val.restrictₛₗ g (basisLift b x V f (b.basis V f i)) =
    basisLift b x W (f ≫ g) (K.val.restrictₛₗ g (b.basis V f i))
  rw [basisLift_apply, b.compatible, basisLift_apply, restrict_comp]

set_option maxHeartbeats 500000 in
private theorem basisLift_rightInverse {E K : X.Modules} {q : ℕ} {U : X.Opensᵒᵖ}
    (p : E ⟶ K) (b : CompatibleBasis K q U) (x : Fin q → E.val.obj U)
    (hx : ∀ i, p.val.app U (x i) = b.basis U (𝟙 U) i)
    (V : X.Opensᵒᵖ) (f : U ⟶ V) (k : K.val.obj V) :
    p.val.app V (basisLift b x V f k) = k := by
  let a := (p.val.app V).hom.comp (basisLift b x V f)
  change a k = (LinearMap.id : K.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] K.val.obj V) k
  apply DFunLike.congr_fun
  apply (b.basis V f).ext
  intro i
  change p.val.app V (basisLift b x V f (b.basis V f i)) = b.basis V f i
  rw [basisLift_apply]
  change p.val.app V (E.val.map f (x i)) = b.basis V f i
  rw [PresheafOfModules.naturality_apply, hx]
  change K.val.restrictₛₗ f (b.basis U (𝟙 U) i) = b.basis V f i
  simpa only [Category.id_comp] using b.compatible U V (𝟙 U) f i

set_option maxHeartbeats 500000 in
private noncomputable def linearSplitOfLift {R A B D : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (i : A →ₗ[R] B) (p : B →ₗ[R] D) (s : D →ₗ[R] B) (hi : Function.Injective i)
    (he : Function.Exact i p) (hs : Function.RightInverse s p) :
    (A × D) ≃ₗ[R] B := by
  let L := i.coprod s
  have hp (v : A × D) : p (L v) = v.2 := by
    change p (i v.1 + s v.2) = v.2
    rw [p.map_add, he.apply_apply_eq_zero, hs, zero_add]
  refine LinearEquiv.ofBijective L ?_
  constructor
  · intro a b h
    have h' : a.2 = b.2 := (hp a).symm.trans ((congrArg p h).trans (hp b))
    refine Prod.ext (hi ?_) h'
    change i a.1 + s a.2 = i b.1 + s b.2 at h
    rw [h'] at h
    exact add_right_cancel h
  · intro b
    have h : p (b - s (p b)) = 0 := by rw [p.map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (he (b - s (p b))).mp h
    exact ⟨(a, p b), by change i a + s (p b) = b; rw [ha, sub_add_cancel]⟩

set_option maxHeartbeats 500000 in
private theorem linearSplitOfLift_apply {R A B D : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (i : A →ₗ[R] B) (p : B →ₗ[R] D) (s : D →ₗ[R] B) (hi : Function.Injective i)
    (he : Function.Exact i p) (hs : Function.RightInverse s p) (v : A × D) :
    linearSplitOfLift i p s hi he hs v = i v.1 + s v.2 := rfl

set_option maxHeartbeats 500000 in
private noncomputable def compatibleSplitBasis {E K L : X.Modules} {a b m : ℕ}
    {U : X.Opensᵒᵖ} (α : CompatibleBasis K a U) (β : CompatibleBasis L b U)
    (σ : Fin a ⊕ Fin b ≃ Fin m)
    (e : ∀ (V : X.Opensᵒᵖ), (U ⟶ V) →
      (K.val.obj V × L.val.obj V) ≃ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
    (he : ∀ (V W : X.Opensᵒᵖ) (f : U ⟶ V) (g : V ⟶ W) (k : K.val.obj V)
      (l : L.val.obj V), E.val.restrictₛₗ g (e V f (k, l)) =
         e W (f ≫ g) (K.val.restrictₛₗ g k, L.val.restrictₛₗ g l)) :
    CompatibleBasis E m U := by
  refine ⟨fun V f => splitBasis (α.basis V f) (β.basis V f) (e V f) σ, ?_⟩
  intro V W f g j
  change E.val.restrictₛₗ g (splitBasis (α.basis V f) (β.basis V f) (e V f) σ j) =
    splitBasis (α.basis W (f ≫ g)) (β.basis W (f ≫ g)) (e W (f ≫ g)) σ j
  simp only [splitBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  cases hj : σ.symm j with
  | inl k =>
    simp only [Module.Basis.prod_apply, hj, Sum.elim_inl, Function.comp_apply]
    change E.val.restrictₛₗ g (e V f (α.basis V f k, 0)) =
      e W (f ≫ g) (α.basis W (f ≫ g) k, 0)
    rw [he, α.compatible, map_zero]
  | inr l =>
    simp only [Module.Basis.prod_apply, hj, Sum.elim_inr, Function.comp_apply]
    change E.val.restrictₛₗ g (e V f (0, β.basis V f l)) =
      e W (f ≫ g) (0, β.basis W (f ≫ g) l)
    rw [he, β.compatible, map_zero]

set_option maxHeartbeats 500000 in
private noncomputable def resolutionCycles (C : ChainComplex X.Modules ℕ) (F : X.Modules) :
    ℕ → X.Modules
  | 0 => F
  | j + 1 => C.cycles (j + 1)

set_option maxHeartbeats 500000 in
private noncomputable def resolutionCyclesIso (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) : ∀ j, C.cycles j ≅ resolutionCycles C F j
  | 0 => C.cycles₀Iso ≪≫ aug
  | _ + 1 => Iso.refl _

set_option maxHeartbeats 500000 in
private noncomputable def resolutionProj (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) (j : ℕ) : C.X (j + 1) ⟶ resolutionCycles C F j :=
  C.toCycles (j + 1) j ≫ (resolutionCyclesIso C aug j).hom

set_option maxHeartbeats 500000 in
private theorem resolutionProj_epi (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) (j : ℕ) (hj : C.ExactAt j) : Epi (resolutionProj C aug j) := by
  have hp : (ComplexShape.down ℕ).prev j = j + 1 := by simp
  have hn : (ComplexShape.down ℕ).next j = j - 1 := by cases j <;> simp
  have hex := (C.exactAt_iff' (j + 1) j (j - 1) hp hn).1 hj
  have ht := C.toCycles_cyclesIsoSc'_hom (j + 1) j (j - 1) hp hn
  haveI : Epi (C.toCycles (j + 1) j) := by
    rw [← epi_comp_iff_of_isIso _ (C.cyclesIsoSc' (j + 1) j (j - 1) hp hn).hom, ht]
    exact hex.epi_toCycles
  unfold resolutionProj
  infer_instance

set_option maxHeartbeats 500000 in
private noncomputable def resolutionShortComplex (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) (j : ℕ) : ShortComplex X.Modules :=
  ShortComplex.mk (C.iCycles (j + 1)) (resolutionProj C aug j) (by
    rw [resolutionProj, ← Category.assoc, ← cancel_mono (resolutionCyclesIso C aug j).inv]
    simp only [Category.assoc, Iso.hom_inv_id, comp_zero, Category.comp_id]
    rw [← cancel_mono (C.iCycles j)]
    simp)

set_option maxHeartbeats 500000 in
private noncomputable def resolutionShortComplex_isKernel (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) (j : ℕ) : IsLimit (KernelFork.ofι (resolutionShortComplex C aug j).f
      (resolutionShortComplex C aug j).zero) := by
  let hs := C.cyclesIsKernel (i := j + 1) (j := j) (by simp)
  haveI : Mono (resolutionShortComplex C aug j).f :=
    inferInstanceAs (Mono (C.iCycles (j + 1)))
  apply KernelFork.IsLimit.ofι' 
  intro W t ht
  let t' : W ⟶ C.X (j + 1) := t
  have ht' : t' ≫ resolutionProj C aug j = 0 := ht
  have h : t' ≫ C.toCycles (j + 1) j = 0 := by
    rw [← cancel_mono (resolutionCyclesIso C aug j).hom, zero_comp, Category.assoc]
    exact ht'
  refine KernelFork.IsLimit.lift' hs t' ?_
  rw [← C.toCycles_i, ← Category.assoc, h, zero_comp]

set_option maxHeartbeats 500000 in
private theorem resolutionCycles_last (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) (n : ℕ) (hC : IsZero (C.X (n + 1))) (h : C.ExactAt n) :
    IsZero (resolutionCycles C F n) := by
  haveI := resolutionProj_epi C aug n h
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cancel_epi (resolutionProj C aug n), Category.comp_id, comp_zero]
  exact hC.eq_of_src _ _


set_option maxHeartbeats 500000 in
private theorem sections_injective {M N : X.Modules} (f : M ⟶ N) [Mono f] (V : X.Opensᵒᵖ) :
    Function.Injective (f.val.app V) :=
  by
    let T : X.Modules ⥤ ModuleCat (X.ringCatSheaf.obj.obj V) :=
      Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj V
    have h : Mono (T.map f) :=
      (Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj V).map_mono f
    exact (ModuleCat.mono_iff_injective _).mp h

set_option maxHeartbeats 500000 in
private theorem sections_exact (S : ShortComplex X.Modules)
    (h : IsLimit (KernelFork.ofι S.f S.zero)) (V : X.Opensᵒᵖ) :
    Function.Exact (S.f.val.app V) (S.g.val.app V) := by
  let T : X.Modules ⥤ ModuleCat (X.ringCatSheaf.obj.obj V) :=
      Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj V
  letI : T.Additive := ⟨rfl⟩
  letI : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive T
  letI : PreservesLimit (parallelPair S.g (0 : S.X₂ ⟶ S.X₃)) T :=
    inferInstanceAs (PreservesLimit _ (Scheme.Modules.toPresheafOfModules X ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.obj V))
  have h' := ShortComplex.exact_of_f_is_kernel (S := S.map T)
    (KernelFork.mapIsLimit _ h T)
  exact LinearMap.exact_iff.mpr h'.moduleCat_range_eq_ker.symm

set_option maxHeartbeats 500000 in
private theorem split_naturality {E K L : X.Modules} {b : ℕ} {U V W : X.Opensᵒᵖ}
    (α : CompatibleBasis L b U) (x : Fin b → E.val.obj U) (i : K ⟶ E) (q : E ⟶ L)
    (hx : ∀ t, q.val.app U (x t) = α.basis U (𝟙 U) t)
    (hi : ∀ Z, Function.Injective (i.val.app Z))
    (he : ∀ Z, Function.Exact (i.val.app Z) (q.val.app Z))
    (f : U ⟶ V) (g : V ⟶ W) (k : K.val.obj V) (l : L.val.obj V) :
    E.val.restrictₛₗ g (linearSplitOfLift (i.val.app V).hom (q.val.app V).hom
      (basisLift α x V f) (hi V) (he V) (basisLift_rightInverse q α x hx V f) (k, l)) =
    linearSplitOfLift (i.val.app W).hom (q.val.app W).hom (basisLift α x W (f ≫ g))
      (hi W) (he W) (basisLift_rightInverse q α x hx W (f ≫ g))
      (K.val.restrictₛₗ g k, L.val.restrictₛₗ g l) := by
  rw [linearSplitOfLift_apply, linearSplitOfLift_apply, map_add, basisLift_naturality]
  exact congrArg (· + basisLift α x W (f ≫ g) (L.val.restrictₛₗ g l))
    (PresheafOfModules.naturality_apply i.val g k).symm

set_option maxHeartbeats 500000 in
private noncomputable def chartOfSurjections {E K : ℕ → X.Modules} {ranks kr : ℕ → ℕ}
    {n : ℕ} {σ : ∀ j < n, Fin (kr (j + 1)) ⊕ Fin (kr j) ≃ Fin (ranks j)}
    {i : ∀ j, K (j + 1) ⟶ E j} {q : ∀ j, E j ⟶ K j} {U : X.Opensᵒᵖ}
    (b : ∀ j ≤ n, CompatibleBasis (K j) (kr j) U)
    (hi : ∀ j < n, ∀ V, Function.Injective ((i j).val.app V))
    (he : ∀ j < n, ∀ V, Function.Exact ((i j).val.app V) ((q j).val.app V))
    (hq : ∀ j < n, Function.Surjective ((q j).val.app U)) :
    ResolutionChart E K ranks kr n σ i q U := by
  classical
  let α (j : ℕ) (hj : j < n) := b j (Nat.le_of_lt hj)
  let x (j : ℕ) (hj : j < n) (t : Fin (kr j)) : (E j).val.obj U :=
    (hq j hj ((α j hj).basis U (𝟙 U) t)).choose
  have hx (j : ℕ) (hj : j < n) (t : Fin (kr j)) :
      (q j).val.app U (x j hj t) = (α j hj).basis U (𝟙 U) t :=
    (hq j hj ((α j hj).basis U (𝟙 U) t)).choose_spec
  let e (j : ℕ) (hj : j < n) (V : X.Opensᵒᵖ) (f : U ⟶ V) :=
    linearSplitOfLift ((i j).val.app V).hom ((q j).val.app V).hom
      (basisLift (α j hj) (x j hj) V f) (hi j hj V) (he j hj V)
        (basisLift_rightInverse (q j) (α j hj) (x j hj) (hx j hj) V f)
  let β (j : ℕ) (hj : j < n) :=
    compatibleSplitBasis (b (j + 1) (Nat.succ_le_of_lt hj)) (α j hj) (σ j hj) (e j hj)
      (fun _ _ f g k l => split_naturality _ _ _ _ (hx j hj) (hi j hj) (he j hj) f g k l)
  refine ⟨b, β, e, ?_, ?_, fun _ _ _ _ => rfl⟩
  · intro j hj V f k
    dsimp only [e]
    rw [linearSplitOfLift_apply]
    simp
  · intro j hj V f v
    dsimp only [e]
    rw [linearSplitOfLift_apply, map_add]
    rw [(he j hj V).apply_apply_eq_zero, zero_add]
    exact basisLift_rightInverse (q j) (α j hj) (x j hj) (hx j hj) V f v.2

set_option maxHeartbeats 500000 in
private def resolutionCycleRanks (ranks : ℕ → ℕ) (n : ℕ) (j : ℕ) : ℕ :=
  Nat.rec 0 (fun a t => ranks (n - (a + 1)) - t) (n - j)

set_option maxHeartbeats 500000 in
private theorem resolutionCycleRanks_step (ranks : ℕ → ℕ) (n j : ℕ) (h : j < n) :
    resolutionCycleRanks ranks n j = ranks j - resolutionCycleRanks ranks n (j + 1) := by
  have h' : n - j = (n - (j + 1)) + 1 := by omega
  unfold resolutionCycleRanks
  rw [h']
  change ranks (n - ((n - (j + 1)) + 1)) - _ = _
  rw [← h', Nat.sub_sub_self (Nat.le_of_lt h)]

set_option maxHeartbeats 500000 in
private theorem resolutionCycleRanks_unique (ranks kr : ℕ → ℕ) (n : ℕ)
    (hz : kr n = 0) (h : ∀ j < n, kr (j + 1) + kr j = ranks j) :
    ∀ j ≤ n, kr j = resolutionCycleRanks ranks n j := by
  suffices h' : ∀ a ≤ n, kr (n - a) = resolutionCycleRanks ranks n (n - a) by
    intro j hj
    simpa only [Nat.sub_sub_self hj] using h' (n - j) (Nat.sub_le _ _)
  intro a
  induction a with
  | zero => simpa [resolutionCycleRanks] using hz
  | succ a ih =>
    intro ha
    have hlt : n - (a + 1) < n := by omega
    have hsucc : n - (a + 1) + 1 = n - a := by omega
    rw [resolutionCycleRanks_step _ _ _ hlt, hsucc, ← ih (by omega)]
    have hh := h _ hlt
    rw [hsucc] at hh
    omega

set_option maxHeartbeats 500000 in
private noncomputable def restrictFreeIso {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (ι : Type u) [Finite ι] :
    (Scheme.Modules.restrictFunctor f).obj (SheafOfModules.free ι) ≅ SheafOfModules.free ι := by
  let T : SheafOfModules X.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf :=
    Scheme.Modules.restrictFunctor f
  letI : PreservesColimitsOfShape (Discrete ι) T :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete ι) (Scheme.Modules.restrictFunctor f))
  exact (SheafOfModules.mapFreeIso T ι (Scheme.Modules.restrictUnitIso f).symm).symm

set_option maxHeartbeats 500000 in
private noncomputable def fromOverFree {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {M : X.Modules} {U : X.Opens} (h : f.opensRange = U) {ι : Type u} [Finite ι]
    (e : M.over U ≅ SheafOfModules.free ι) :
    M.restrict f ≅ SheafOfModules.free ι := by
  subst U
  let U := f.opensRange
  let g := f.isoOpensRange.hom
  let G : SheafOfModules (X.ringCatSheaf.over U) ⥤ SheafOfModules U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overEquiv U).functor
  letI : PreservesColimitsOfShape (Discrete ι) G :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete ι) (Scheme.Modules.overEquiv U).functor)
  let T := Scheme.Modules.restrictFunctor g
  let eG : G.obj (SheafOfModules.unit (X.ringCatSheaf.over U)) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit _) ≪≫
      Scheme.Modules.restrictUnitIso U.ι
  exact ((Scheme.Modules.restrictFunctorCongr f.isoOpensRange_hom_ι).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp g U.ι).app M ≪≫
    T.mapIso ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    T.mapIso (G.mapIso e) ≪≫ T.mapIso (SheafOfModules.mapFreeIso G ι eG.symm).symm ≪≫
    restrictFreeIso g ι

set_option maxHeartbeats 500000 in
private noncomputable def toOverFree {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {M : X.Modules} {U : X.Opens} (h : f.opensRange = U) {ι : Type u} [Finite ι]
    (e : M.restrict f ≅ SheafOfModules.free ι) :
    M.over U ≅ SheafOfModules.free ι := by
  subst U
  let U := f.opensRange
  let g := f.isoOpensRange.inv
  let G : SheafOfModules (X.ringCatSheaf.over U) ⥤ SheafOfModules U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overEquiv U).functor
  letI : PreservesColimitsOfShape (Discrete ι) G :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete ι) (Scheme.Modules.overEquiv U).functor)
  let T := Scheme.Modules.restrictFunctor g
  let eG : G.obj (SheafOfModules.unit (X.ringCatSheaf.over U)) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit _) ≪≫
      Scheme.Modules.restrictUnitIso U.ι
  refine (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso ?_
  exact (Scheme.Modules.overFunctorEquiv U).app M ≪≫
    ((Scheme.Modules.restrictFunctorCongr f.isoOpensRange_inv_comp).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp g f).app M ≪≫
    T.mapIso e ≪≫ restrictFreeIso g ι ≪≫ SheafOfModules.mapFreeIso G ι eG.symm

set_option maxHeartbeats 500000 in
private noncomputable def restrictOverFree {X : Scheme.{u}} {M : X.Modules}
    {U V : X.Opens} (h : V ≤ U) {ι : Type u} [Finite ι] (e : M.over U ≅ SheafOfModules.free ι) :
    M.over V ≅ SheafOfModules.free ι := by
  let F := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
  exact ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M).symm ≪≫
    F.mapIso e ≪≫
    (SheafOfModules.mapFreeIso F ι (SheafOfModules.overMapUnitIso (homOfLE h)).symm).symm

set_option maxHeartbeats 500000 in
private noncomputable def sectionsRestrictRingIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (V : Y.Opens) {U : X.Opens} (h : f ''ᵁ V = U) :
    Γ(X, U) ≅ Γ(Y, V) :=
  X.presheaf.mapIso (eqToIso h).op ≪≫ f.appIso V

set_option maxHeartbeats 500000 in
private noncomputable def sectionsRestrictAddIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (V : Y.Opens) {U : X.Opens} (h : f ''ᵁ V = U) :
    Γ(M, U) ≅ Γ(M.restrict f, V) :=
  M.presheaf.mapIso (eqToIso h).op ≪≫ (M.restrictAppIso f V).symm

set_option maxHeartbeats 500000 in
private theorem sectionsRestrictAddIso_smul {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (V : Y.Opens) {U : X.Opens} (h : f ''ᵁ V = U)
    (r : Γ(X, U)) (m : Γ(M, U)) :
    (sectionsRestrictAddIso f M V h).hom (r • m) =
      (sectionsRestrictRingIso f V h).hom r • (sectionsRestrictAddIso f M V h).hom m := by
  subst U
  simpa only [sectionsRestrictAddIso, sectionsRestrictRingIso, eqToIso_refl, Iso.op_refl,
    Functor.mapIso_refl, Iso.refl_trans, Iso.symm_hom] using M.smul_restrictAppIso_inv_apply f V r m

set_option maxHeartbeats 500000 in
private noncomputable def sectionsRestrictEquiv {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (V : Y.Opens) {U : X.Opens} (h : f ''ᵁ V = U) :
    @LinearEquiv Γ(X, U) Γ(Y, V) _ _
      (sectionsRestrictRingIso f V h).commRingCatIsoToRingEquiv.toRingHom
      (sectionsRestrictRingIso f V h).commRingCatIsoToRingEquiv.symm.toRingHom
      (RingHomInvPair.of_ringEquiv (sectionsRestrictRingIso f V h).commRingCatIsoToRingEquiv)
      (RingHomInvPair.of_ringEquiv_symm (sectionsRestrictRingIso f V h).commRingCatIsoToRingEquiv)
      Γ(M, U) Γ(M.restrict f, V) _ _ _ _ := by
  let e := sectionsRestrictAddIso f M V h
  let q := (sectionsRestrictRingIso f V h).commRingCatIsoToRingEquiv
  letI : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  letI : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv_symm q
  exact
    { toFun := e.hom
      invFun := e.inv
      left_inv := e.hom_inv_id_apply
      right_inv := e.inv_hom_id_apply
      map_add' := map_add (ConcreteCategory.hom e.hom)
      map_smul' := sectionsRestrictAddIso_smul f M V h }

set_option maxHeartbeats 500000 in
private theorem fromSpec_top_image {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ''ᵁ ⊤ = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]

set_option maxHeartbeats 500000 in
private theorem sectionsRestrictRingIso_top {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    (sectionsRestrictRingIso hU.fromSpec ⊤ (fromSpec_top_image hU)).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
  unfold sectionsRestrictRingIso
  rw [Iso.trans_hom, Scheme.Hom.appIso_hom]
  simp only [Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op]
  rw [hU.fromSpec.naturality_assoc, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  rw [Subsingleton.elim (a := _ ≫ _) (b := 𝟙 (op (⊤ : (Spec Γ(X, U)).Opens))),
    (Spec Γ(X, U)).presheaf.map_id, Category.comp_id]

set_option maxHeartbeats 500000 in
private noncomputable def affineSectionsEquiv {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules) :
    Γ(M, U) ≃ₗ[Γ(X, U)] (moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) :=
  let e := sectionsRestrictAddIso hU.fromSpec M ⊤ (fromSpec_top_image hU)
  { toFun := e.hom
    invFun := e.inv
    left_inv := e.hom_inv_id_apply
    right_inv := e.inv_hom_id_apply
    map_add' := map_add (ConcreteCategory.hom e.hom)
    map_smul' := fun r m => by
      have he := sectionsRestrictAddIso_smul hU.fromSpec M ⊤ (fromSpec_top_image hU) r m
      rw [sectionsRestrictRingIso_top] at he
      exact he }


private abbrev specBasicOpen (R : CommRingCat.{u}) (a : R) : (Spec R).Opens :=
  PrimeSpectrum.basicOpen a

set_option maxHeartbeats 500000 in
private theorem semilinear_finrank {A B M N : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (e : A ≃+* B) (l : @LinearEquiv A B _ _ e.toRingHom e.symm.toRingHom
      (RingHomInvPair.of_ringEquiv e) (RingHomInvPair.of_ringEquiv_symm e) M N _ _ _ _) :
    Module.finrank A M = Module.finrank B N := by
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv e l.toAddEquiv e.bijective l.map_smulₛₗ)

set_option maxHeartbeats 500000 in
private theorem localized_free_transport {R A M N : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module A N] [IsScalarTower R A N] (a : R) [IsLocalization.Away a A]
    (f : M →ₗ[R] N) [IsLocalizedModule (.powers a) f]
    [Module.Free (Localization.Away a) (LocalizedModule.Away a M)] : Module.Free A N := by
  let B := Localization.Away a
  let P := LocalizedModule.Away a M
  let e := IsLocalization.algEquiv (.powers a) A B
  letI : Module A P := Module.compHom P e.toRingHom
  letI : IsScalarTower R A P := IsScalarTower.of_algebraMap_smul fun r p => by
    change e (algebraMap R A r) • p = r • p
    rw [e.commutes, algebraMap_smul B]
  let e' := e.toRingEquiv
  letI : RingHomInvPair e'.toRingHom e'.symm.toRingHom := RingHomInvPair.of_ringEquiv e'
  letI : RingHomInvPair e'.symm.toRingHom e'.toRingHom := RingHomInvPair.of_ringEquiv_symm e'
  let l : P ≃ₛₗ[e'.symm.toRingHom] P :=
    { __ := AddEquiv.refl P
      map_smul' := fun b p => by
        change b • p = e (e.symm b) • p
        rw [e.apply_symm_apply] }
  letI : Module.Free A P := Module.Free.of_equiv l
  exact Module.Free.of_equiv
    ((IsLocalizedModule.iso (.powers a) f).extendScalarsOfIsLocalization (.powers a) A)

set_option maxHeartbeats 500000 in
private theorem spec_basicOpen_free {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (a : R)
    [Module.Free (Localization.Away a)
      (LocalizedModule.Away a (moduleSpecΓFunctor.obj M))] :
    Module.Free Γ(Spec R, specBasicOpen R a) Γ(M, specBasicOpen R a) := by
  let D : (Spec R).Opens := specBasicOpen R a
  let g : moduleSpecΓFunctor.obj M →ₗ[R] Γ(M, D) :=
    ((modulesSpecToSheaf.obj M).obj.map (homOfLE (show D ≤ ⊤ from le_top)).op).hom
  letI : IsLocalizedModule (.powers a) g :=
    (isIso_fromTildeΓ_iff_isLocalizing M).1 inferInstance a
  exact localized_free_transport (A := Γ(Spec R, specBasicOpen R a)) a g

set_option maxHeartbeats 500000 in
private theorem spec_basicOpen_finite {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] [Module.Finite R (moduleSpecΓFunctor.obj M)] (a : R) :
    Module.Finite Γ(Spec R, specBasicOpen R a) Γ(M, specBasicOpen R a) := by
  let D : (Spec R).Opens := specBasicOpen R a
  let g : moduleSpecΓFunctor.obj M →ₗ[R] Γ(M, D) :=
    ((modulesSpecToSheaf.obj M).obj.map (homOfLE (show D ≤ ⊤ from le_top)).op).hom
  letI : IsLocalizedModule (.powers a) g :=
    (isIso_fromTildeΓ_iff_isLocalizing M).1 inferInstance a
  exact Module.Finite.of_isLocalizedModule (.powers a) g

set_option maxHeartbeats 500000 in
private theorem spec_basicOpen_finrank {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (a : R) (ha : Submonoid.powers a ≤ R⁰) :
    Module.finrank Γ(Spec R, specBasicOpen R a) Γ(M, specBasicOpen R a) =
      Module.finrank R (moduleSpecΓFunctor.obj M) := by
  let D : (Spec R).Opens := specBasicOpen R a
  let g : moduleSpecΓFunctor.obj M →ₗ[R] Γ(M, D) :=
    ((modulesSpecToSheaf.obj M).obj.map (homOfLE (show D ≤ ⊤ from le_top)).op).hom
  letI : IsLocalizedModule (.powers a) g :=
    (isIso_fromTildeΓ_iff_isLocalizing M).1 inferInstance a
  exact (IsLocalization.finrank_eq Γ(Spec R, specBasicOpen R a) (.powers a) ha).trans
    (IsLocalizedModule.finrank_eq (.powers a) g ha)

set_option maxHeartbeats 500000 in
private theorem affine_basicOpen_finrank {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (M : X.Modules)
    [(M.restrict hU.fromSpec).IsQuasicoherent]
    (a : Γ(X, U)) (ha : a ≠ 0) :
    Module.finrank Γ(X, X.basicOpen a) Γ(M, X.basicOpen a) =
      Module.finrank Γ(X, U) Γ(M, U) := by
  let h := hU.fromSpec_image_basicOpen a
  refine (semilinear_finrank (A := Γ(X, X.basicOpen a)) (B := Γ(Spec Γ(X, U), specBasicOpen Γ(X, U) a))
    (M := Γ(M, X.basicOpen a)) (N := Γ(M.restrict hU.fromSpec, specBasicOpen Γ(X, U) a))
    (sectionsRestrictRingIso hU.fromSpec _ h).commRingCatIsoToRingEquiv
    (sectionsRestrictEquiv hU.fromSpec M _ h)).trans ?_
  exact (spec_basicOpen_finrank (M.restrict hU.fromSpec) a
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha))).trans
    (affineSectionsEquiv hU M).finrank_eq.symm

set_option maxHeartbeats 500000 in
private theorem affine_basicOpen_free {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules) [(M.restrict hU.fromSpec).IsQuasicoherent]
    (a : Γ(X, U)) [Module.Free (Localization.Away a)
      (LocalizedModule.Away a (moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)))] :
    Module.Free Γ(X, X.basicOpen a) Γ(M, X.basicOpen a) := by
  letI := spec_basicOpen_free (M.restrict hU.fromSpec) a
  let e := (sectionsRestrictRingIso hU.fromSpec _ (hU.fromSpec_image_basicOpen a)).commRingCatIsoToRingEquiv
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  exact Module.Free.of_equiv (R := Γ(Spec Γ(X, U), specBasicOpen Γ(X, U) a))
    (M := Γ(M.restrict hU.fromSpec, specBasicOpen Γ(X, U) a))
    (sectionsRestrictEquiv hU.fromSpec M _
    (hU.fromSpec_image_basicOpen a)).symm

set_option maxHeartbeats 500000 in
private theorem affine_basicOpen_finite {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules) [(M.restrict hU.fromSpec).IsQuasicoherent]
    [Module.Finite Γ(X, U) Γ(M, U)] (a : Γ(X, U)) :
    Module.Finite Γ(X, X.basicOpen a) Γ(M, X.basicOpen a) := by
  letI : Module.Finite Γ(X, U) (moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) :=
    Module.Finite.of_surjective (affineSectionsEquiv hU M).toLinearMap
      (affineSectionsEquiv hU M).surjective
  let D := specBasicOpen Γ(X, U) a
  letI : Module.Finite Γ(Spec Γ(X, U), D) Γ(M.restrict hU.fromSpec, D) :=
    spec_basicOpen_finite (M.restrict hU.fromSpec) a
  let q := (sectionsRestrictRingIso hU.fromSpec D (hU.fromSpec_image_basicOpen a)).commRingCatIsoToRingEquiv
  letI : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  letI : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv_symm q
  let e := sectionsRestrictEquiv hU.fromSpec M D (hU.fromSpec_image_basicOpen a)
  exact Module.Finite.of_surjective (R := Γ(Spec Γ(X, U), D))
    (M := Γ(M.restrict hU.fromSpec, D)) e.symm.toLinearMap e.symm.surjective

set_option maxHeartbeats 500000 in
private theorem affineGamma_epi {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f] :
    Epi (moduleSpecΓFunctor.map f) := by
  let G := moduleSpecΓFunctor (R := R)
  let T := tilde.functor R
  let a : T.obj (G.obj M) ⟶ M := M.fromTildeΓ
  let b : T.obj (G.obj N) ⟶ N := N.fromTildeΓ
  letI : IsIso a := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  letI : IsIso b := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have hn : T.map (G.map f) ≫ b = a ≫ f :=
    Scheme.Modules.fromTildeΓNatTrans.naturality f
  apply T.epi_of_epi_map
  have h : T.map (G.map f) = a ≫ f ≫ inv b := by
    rw [← cancel_mono b, hn, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  rw [h]
  infer_instance

set_option maxHeartbeats 500000 in
private theorem affineSections_surjective {M N : X.Modules} (f : M ⟶ N) [Epi f]
    {U : X.Opens} (hU : IsAffineOpen U)
    [(M.restrict hU.fromSpec).IsQuasicoherent] [(N.restrict hU.fromSpec).IsQuasicoherent] :
    Function.Surjective (f.val.app (op U)) := by
  let T := Scheme.Modules.restrictFunctor hU.fromSpec
  haveI : Epi (T.map f) := T.map_epi f
  have h := (ModuleCat.epi_iff_surjective _).mp (affineGamma_epi (T.map f))
  let i : op U ⟶ op (hU.fromSpec ''ᵁ ⊤) := (eqToHom (fromSpec_top_image hU)).op
  have h' : Function.Surjective (f.val.app (op (hU.fromSpec ''ᵁ ⊤))) := h
  intro b
  obtain ⟨a, ha⟩ := h' (N.val.map i b)
  let e := M.presheaf.mapIso (asIso i)
  refine ⟨e.inv a, ?_⟩
  have hi := (ConcreteCategory.bijective_of_isIso ((N.presheaf.mapIso (asIso i)).hom)).1
  apply hi
  change N.val.map i (f.val.app (op U) (e.inv a)) = N.val.map i b
  refine (PresheafOfModules.naturality_apply f.val i (e.inv a)).symm.trans ?_
  have hh : M.val.map i (e.inv a) = a := e.inv_hom_id_apply a
  rw [hh]
  exact ha

set_option maxHeartbeats 500000 in
private theorem sections_zero {M : X.Modules} (hM : IsZero M) (V : X.Opensᵒᵖ) :
    Subsingleton (M.val.obj V) := by
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero _).mpr
  exact congrArg (fun f : M ⟶ M => f.val.app V) (hM.eq_of_src (𝟙 M) 0)

set_option maxHeartbeats 500000 in
private noncomputable def zeroCompatibleBasis {M : X.Modules} (hM : IsZero M) (U : X.Opensᵒᵖ) :
    CompatibleBasis M 0 U :=
  ⟨fun V _ => letI := sections_zero hM V; Module.Basis.empty (M.val.obj V), fun _ _ _ _ i => Fin.elim0 i⟩

set_option maxHeartbeats 500000 in
private noncomputable def zeroFreeSpec {R : CommRingCat.{u}} {M : (Spec R).Modules} (hM : IsZero M) :
    M ≅ SheafOfModules.free (ULift.{u} (Fin 0)) := by
  let P := ModuleCat.of R (ULift.{u} (Fin 0) →₀ R)
  let Q := tilde.functor R
  letI : Subsingleton P := inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) →₀ R))
  have hP := Q.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr ‹Subsingleton P›)
  exact hM.iso hP ≪≫ tildeFinsupp _

set_option maxHeartbeats 500000 in
private noncomputable def resolutionTermFreeSpec
    (C : ChainComplex X.Modules ℕ) (n : ℕ) {ranks : ℕ → ℕ}
    (hBound : ∀ j, n ≤ j → IsZero (C.X (j + 1)))
    {U : X.Opens} (hU : IsAffineOpen U)
    (hFree : ∀ j < n, Nonempty ((C.X (j + 1)).over U ≅
      SheafOfModules.free (ULift.{u} (Fin (ranks j)))))
    (j : ℕ) : ∃ d : ℕ, Nonempty ((C.X (j + 1)).restrict hU.fromSpec ≅
      SheafOfModules.free (ULift.{u} (Fin d))) := by
  by_cases hj : j < n
  · exact ⟨ranks j, ⟨fromOverFree hU.fromSpec hU.opensRange_fromSpec (hFree j hj).some⟩⟩
  · let T : X.Modules ⥤ (Spec Γ(X, U)).Modules := Scheme.Modules.restrictFunctor hU.fromSpec
    letI : T.Additive := ⟨rfl⟩
    letI : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive T
    exact ⟨0, ⟨zeroFreeSpec (T.map_isZero (hBound j (Nat.le_of_not_gt hj)))⟩⟩

set_option maxHeartbeats 500000 in
private theorem resolutionCycles_quasicoherent
    (C : ChainComplex X.Modules ℕ) {F : X.Modules} (aug : C.X 0 ≅ F)
    (hExact : ∀ j, C.ExactAt j)
    {U : X.Opens} (hU : IsAffineOpen U)
    (hFree : ∀ j, ∃ d : ℕ, Nonempty ((C.X (j + 1)).restrict hU.fromSpec ≅
      SheafOfModules.free (ULift.{u} (Fin d))))
    (j : ℕ) : ((resolutionCycles C F j).restrict hU.fromSpec).IsQuasicoherent := by
  let S := resolutionShortComplex C aug j
  let T : X.Modules ⥤ SheafOfModules (Spec Γ(X, U)).ringCatSheaf :=
    Scheme.Modules.restrictFunctor hU.fromSpec
  letI : PreservesColimit (parallelPair
      (resolutionProj C aug (j + 1) ≫ S.f) 0) T :=
    inferInstanceAs (PreservesColimit _ (Scheme.Modules.restrictFunctor hU.fromSpec))
  letI : T.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : Epi S.g := resolutionProj_epi C aug j (hExact j)
  let H := (ShortComplex.exact_of_f_is_kernel (S := S)
    (resolutionShortComplex_isKernel C aug j)).gIsCokernel
  let l := resolutionProj C aug (j + 1) ≫ S.f
  have hl : l ≫ S.g = 0 := by
    let t : C.X (j + 1 + 1) ⟶ S.X₁ := resolutionProj C aug (j + 1)
    exact (Category.assoc t S.f S.g).trans (by rw [S.zero, comp_zero])
  let H' : IsColimit (CokernelCofork.ofπ S.g hl) :=
    isCokernelEpiComp H (resolutionProj C aug (j + 1))
      (hg := resolutionProj_epi C aug (j + 1) (hExact (j + 1))) rfl
  let H'' := CokernelCofork.mapIsColimit _ H' T
  obtain ⟨a, ⟨e⟩⟩ := hFree (j + 1)
  obtain ⟨b, ⟨d⟩⟩ := hFree j
  let e' : T.obj (C.X (j + 1 + 1)) ≅ SheafOfModules.free (ULift.{u} (Fin a)) := e
  let d' : T.obj S.X₂ ≅ SheafOfModules.free (ULift.{u} (Fin b)) := d
  let l' := e'.inv ≫ T.map l ≫ d'.hom
  let q' := d'.inv ≫ T.map S.g
  have hm : T.map l ≫ T.map S.g = 0 := by
    rw [← T.map_comp, hl, T.map_zero]
  have h' : l' ≫ q' = 0 := by
    simp only [l', q', Category.assoc, Iso.hom_inv_id_assoc, hm, comp_zero]
  let P := SheafOfModules.presentationOfIsCokernelFree l' q' h'
    (IsCokernel.ofIso _ H'' _ e' d' (Iso.refl _) (by simp [l']) (by
      change d'.hom ≫ q' = T.map S.g ≫ 𝟙 _
      simp [q'] <;> rfl))
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).2
  exact isIso_fromTildeΓ_of_presentation _ P

set_option maxHeartbeats 500000 in
private theorem resolutionTerm_quasicoherent
    {R : CommRingCat.{u}} {M : (Spec R).Modules}
    (h : ∃ d : ℕ, Nonempty (M ≅ SheafOfModules.free (ULift.{u} (Fin d)))) :
    M.IsQuasicoherent := by
  obtain ⟨d, ⟨e⟩⟩ := h
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).2
  apply isIso_fromTildeΓ_iff.mpr
  exact ⟨_, ⟨tildeFinsupp (ULift.{u} (Fin d)) ≪≫ e.symm⟩⟩

set_option maxHeartbeats 500000 in
private noncomputable def affineFreeOfSections {U : X.Opens} (hU : IsAffineOpen U)
    (M : X.Modules) [(M.restrict hU.fromSpec).IsQuasicoherent]
    [Nontrivial Γ(X, U)] [Module.Finite Γ(X, U) Γ(M, U)] [Module.Free Γ(X, U) Γ(M, U)] :
    M.over U ≅ SheafOfModules.free (ULift.{u} (Fin (Module.finrank Γ(X, U) Γ(M, U)))) := by
  let e := affineSectionsEquiv hU M
  let b := (Module.finBasis Γ(X, U) Γ(M, U)).map e
  let b' := b.reindex (Equiv.ulift.symm)
  exact toOverFree hU.fromSpec hU.opensRange_fromSpec
    ((asIso (M.restrict hU.fromSpec).fromTildeΓ).symm ≪≫
      (tilde.functor Γ(X, U)).mapIso b'.repr.toModuleIso ≪≫ tildeFinsupp _)

set_option maxHeartbeats 500000 in
private theorem affine_free_near_PID [IsIntegral X] [IsLocallyNoetherian X]
    {U : X.Opens} (hU : IsAffineOpen U) (M : X.Modules)
    [(M.restrict hU.fromSpec).IsQuasicoherent]
    [Module.Finite Γ(X, U) Γ(M, U)] [Module.IsTorsionFree Γ(X, U) Γ(M, U)]
    (x : X) (hx : x ∈ U) [IsPrincipalIdealRing (X.presheaf.stalk x)] :
    ∃ a : Γ(X, U), x ∈ X.basicOpen a ∧
      Module.Free Γ(X, X.basicOpen a) Γ(M, X.basicOpen a) ∧
      Module.Finite Γ(X, X.basicOpen a) Γ(M, X.basicOpen a) := by
  let R := Γ(X, U)
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  letI : IsDomain R := inferInstanceAs (IsDomain Γ(X, U))
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let p := hU.primeIdealOf ⟨x, hx⟩
  letI : Algebra R (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk x)
    (Localization.AtPrime p.asIdeal)
  letI : IsPrincipalIdealRing (Localization.AtPrime p.asIdeal) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  let L := moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)
  let l := affineSectionsEquiv hU M
  letI : Module.Finite R L := Module.Finite.of_surjective l.toLinearMap l.surjective
  letI : Module.IsTorsionFree R L :=
    l.symm.injective.moduleIsTorsionFree _ (fun a b => l.symm.map_smul a b)
  obtain ⟨a, ha, hfree⟩ := localizedModule_free_at_PID (M := L) p
  have hxa : x ∈ X.basicOpen a := by
    rw [← hU.fromSpec_image_basicOpen a]
    exact ⟨hU.primeIdealOf ⟨x, hx⟩, ha, hU.fromSpec_primeIdealOf _⟩
  exact ⟨a, hxa, affine_basicOpen_free hU M a, affine_basicOpen_finite hU M a⟩

set_option maxHeartbeats 500000 in
private theorem compatibleBasis_genericRank [IsIntegral X] {M : X.Modules} [M.IsQuasicoherent]
    {r d : ℕ} (hr : HasGenericRank M r) {W : X.Opens} [Nonempty W]
    (b : CompatibleBasis M d (op W)) : d = r := by
  obtain ⟨U, hU, hUn, hUr⟩ := hr
  letI := hUn
  have hg := generic_mem_of_nonempty (X := X) U
  have hw := generic_mem_of_nonempty (X := X) W
  obtain ⟨V, hV, hv, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := genericPoint X) hw
  obtain ⟨a, c, hac, ha⟩ := exists_basicOpen_le_affine_inter hU hV _ ⟨hg, hv⟩
  have ha' : a ≠ 0 := by
    intro h
    subst a
    simpa using ha
  let B := X.basicOpen a
  letI : Nonempty B := ⟨⟨genericPoint X, ha⟩⟩
  letI : StrongRankCondition (X.ringCatSheaf.obj.obj (op B)) :=
    inferInstanceAs (StrongRankCondition Γ(X, B))
  let be := b.basis (op B) (homOfLE (show B ≤ W from
    hac.trans_le ((X.basicOpen_le c).trans hVW))).op
  have hbr : Module.finrank Γ(X, B) Γ(M, B) = d := by
    change Module.finrank (X.ringCatSheaf.obj.obj (op B)) (M.val.obj (op B)) = d
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis be
  exact hbr.symm.trans ((affine_basicOpen_finrank hU M a ha').trans
    (Module.finrank_eq_of_rank_eq hUr))

set_option maxHeartbeats 500000 in
private theorem resolutionTerm_frames (C : ChainComplex X.Modules ℕ) (n : ℕ)
    (ranks : ℕ → ℕ) (hFree : ∀ j < n, HasLocalRank (C.X (j + 1)) (ranks j)) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∀ j < n, Nonempty ((C.X (j + 1)).over U ≅
        SheafOfModules.free (ULift.{u} (Fin (ranks j)))) := by
  classical
  choose A hx he using fun i : Fin n => hFree i i.isLt x
  have hw : x ∈ (⨅ i, A i) := by
    change x ∈ (↑(⨅ i, A i) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  obtain ⟨U, hU, hu, hle⟩ := exists_isAffineOpen_mem_and_subset hw
  exact ⟨U, hU, hu, fun j hj => ⟨restrictOverFree
    (hle.trans (iInf_le A (⟨j, hj⟩ : Fin n))) (he ⟨j, hj⟩).some⟩⟩

set_option maxHeartbeats 500000 in
private theorem resolutionSections_surjective (C : ChainComplex X.Modules ℕ) {F : X.Modules}
    (aug : C.X 0 ≅ F) (hExact : ∀ j, C.ExactAt j)
    {U : X.Opens} (hU : IsAffineOpen U)
    (hFree : ∀ j, ∃ d : ℕ, Nonempty ((C.X (j + 1)).restrict hU.fromSpec ≅
      SheafOfModules.free (ULift.{u} (Fin d)))) (j : ℕ) :
    Function.Surjective ((resolutionProj C aug j).val.app (op U)) := by
  letI := resolutionProj_epi C aug j (hExact j)
  letI := resolutionTerm_quasicoherent (hFree j)
  letI := resolutionCycles_quasicoherent C aug hExact hU hFree j
  exact affineSections_surjective _ hU

set_option maxHeartbeats 500000 in
private theorem resolutionCycle_free [IsIntegral X] [IsLocallyNoetherian X]
    (C : ChainComplex X.Modules ℕ) {F : X.Modules} (aug : C.X 0 ≅ F)
    (hExact : ∀ j, C.ExactAt j) (hTF : IsTorsionFree F)
    (n : ℕ) (hBound : ∀ j, n ≤ j → IsZero (C.X (j + 1))) (ranks : ℕ → ℕ)
    {U : X.Opens} (hU : IsAffineOpen U)
    (he : ∀ j < n, Nonempty ((C.X (j + 1)).over U ≅
      SheafOfModules.free (ULift.{u} (Fin (ranks j)))))
    (x : X) (hx : x ∈ U) [IsPrincipalIdealRing (X.presheaf.stalk x)] (j : ℕ) (hj : j < n) :
    ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ ∃ d : ℕ,
      Nonempty (CompatibleBasis (resolutionCycles C F j) d (op V)) := by
  let M := resolutionCycles C F j
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  let hFree := resolutionTermFreeSpec (ranks := ranks) C n hBound hU he
  letI : (M.restrict hU.fromSpec).IsQuasicoherent :=
    resolutionCycles_quasicoherent C aug hExact hU hFree j
  let b := (compatibleBasisOfFree (he j hj).some).basis (op U) (𝟙 (op U))
  letI : Module.Finite (X.ringCatSheaf.obj.obj (op U)) ((C.X (j + 1)).val.obj (op U)) :=
    Module.Finite.of_basis b
  letI : Module.Finite Γ(X, U) Γ(M, U) :=
    Module.Finite.of_surjective ((resolutionProj C aug j).val.app (op U)).hom
      (resolutionSections_surjective C aug hExact hU hFree j)
  haveI : IsDomain Γ(X, U) := inferInstance
  letI : Module.IsTorsionFree Γ(X, U) Γ(M, U) := by
    cases j with
    | zero => exact sections_torsionFree hTF U
    | succ j =>
      let i : resolutionCycles C F (j + 1) ⟶ C.X (j + 1) := C.iCycles (j + 1)
      letI : Mono i := inferInstanceAs (Mono (C.iCycles (j + 1)))
      let bi := (compatibleBasisOfFree (he j (by omega)).some).basis (op U) (𝟙 (op U))
      letI : Module.IsTorsionFree (X.ringCatSheaf.obj.obj (op U))
          ((C.X (j + 1)).val.obj (op U)) := bi.isTorsionFree
      have h : Module.IsTorsionFree (X.ringCatSheaf.obj.obj (op U))
          ((resolutionCycles C F (j + 1)).val.obj (op U)) :=
        Function.Injective.moduleIsTorsionFree
          (R := X.ringCatSheaf.obj.obj (op U))
          (M := (resolutionCycles C F (j + 1)).val.obj (op U))
          (N := (C.X (j + 1)).val.obj (op U))
          (fun x => (i.val.app (op U)).hom x)
          (sections_injective i (op U))
          (fun a b => (i.val.app (op U)).hom.map_smul a b)
      exact h
  obtain ⟨a, ha, hfr, hfin⟩ := affine_free_near_PID hU M x hx
  let V := X.basicOpen a
  let hV := hU.basicOpen a
  letI : Nonempty V := ⟨⟨x, ha⟩⟩
  letI : (M.restrict hV.fromSpec).IsQuasicoherent :=
    resolutionCycles_quasicoherent C aug hExact hV
      (resolutionTermFreeSpec (ranks := ranks) C n hBound hV
        (fun j hj => ⟨restrictOverFree (X.basicOpen_le a) (he j hj).some⟩)) j
  exact ⟨V, ha, X.basicOpen_le a, _, ⟨compatibleBasisOfFree (affineFreeOfSections hV M)⟩⟩

set_option maxHeartbeats 500000 in
private theorem splitBasis_rank {E K L : X.Modules} {a b d : ℕ} {U : X.Opensᵒᵖ}
    [Nontrivial (X.ringCatSheaf.obj.obj U)]
    (α : CompatibleBasis K a U) (β : CompatibleBasis L b U)
    (γ : CompatibleBasis E d U) (i : K ⟶ E) (q : E ⟶ L)
    (hi : Function.Injective (i.val.app U)) (he : Function.Exact (i.val.app U) (q.val.app U))
    (hq : Function.Surjective (q.val.app U)) : a + b = d := by
  classical
  let x (t : Fin b) := (hq (β.basis U (𝟙 U) t)).choose
  have hx (t : Fin b) : q.val.app U (x t) = β.basis U (𝟙 U) t :=
    (hq (β.basis U (𝟙 U) t)).choose_spec
  let e := linearSplitOfLift (i.val.app U).hom (q.val.app U).hom
    (basisLift β x U (𝟙 U)) hi he (basisLift_rightInverse q β x hx U (𝟙 U))
  let d' := ((α.basis U (𝟙 U)).prod (β.basis U (𝟙 U))).map e
  have h₁ := Module.finrank_eq_card_basis d'
  have h₂ := Module.finrank_eq_card_basis (γ.basis U (𝟙 U))
  simpa only [h₂, Fintype.card_sum, Fintype.card_fin] using h₁.symm

set_option maxHeartbeats 500000 in
private theorem resolution_locally_split [IsIntegral X] [IsLocallyNoetherian X]
    (C : ChainComplex X.Modules ℕ) {F : X.Modules} (aug : C.X 0 ≅ F)
    (hExact : ∀ j, C.ExactAt j) (hTF : IsTorsionFree F)
    (n : ℕ) (hBound : ∀ j, n ≤ j → IsZero (C.X (j + 1))) (ranks : ℕ → ℕ)
    (hFree : ∀ j < n, HasLocalRank (C.X (j + 1)) (ranks j))
    (x : X) [IsPrincipalIdealRing (X.presheaf.stalk x)] :
    ∃ W : X.Opens, x ∈ W ∧ ∃ d : ℕ → ℕ, d n = 0 ∧
      (∀ j ≤ n, Nonempty (CompatibleBasis (resolutionCycles C F j) (d j) (op W))) ∧
      (∀ j < n, Function.Surjective ((resolutionProj C aug j).val.app (op W))) ∧
      (∀ j < n, d (j + 1) + d j = ranks j) := by
  classical
  obtain ⟨U, hU, hx, he⟩ := resolutionTerm_frames C n ranks hFree x
  choose A ha hAU d b using fun j : Fin n =>
    resolutionCycle_free C aug hExact hTF n hBound ranks hU he x hx j j.isLt
  have hw₀ : x ∈ U ⊓ ⨅ j, A j := by
    refine ⟨hx, ?_⟩
    change x ∈ (↑(⨅ j, A j) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr ha
  obtain ⟨W, hW, hw, hle⟩ := exists_isAffineOpen_mem_and_subset hw₀
  have hWU : W ≤ U := hle.trans inf_le_left
  have hWA (j : Fin n) : W ≤ A j := hle.trans (inf_le_right.trans (iInf_le A j))
  let d' (j : ℕ) : ℕ := if hj : j < n then d ⟨j, hj⟩ else 0
  have hn : d' n = 0 := by simp [d']
  let k (j : ℕ) (hj : j ≤ n) : CompatibleBasis (resolutionCycles C F j) (d' j) (op W) := by
    by_cases h : j < n
    · simpa only [d', dif_pos h] using (b ⟨j, h⟩).some.restrict (homOfLE (hWA ⟨j, h⟩)).op
    · have h' : j = n := by omega
      subst j
      rw [hn]
      exact zeroCompatibleBasis (resolutionCycles_last C aug n (hBound n le_rfl) (hExact n)) _
  let hwFree (j : ℕ) (hj : j < n) :=
    restrictOverFree hWU (he j hj).some
  have hwFree' := resolutionTermFreeSpec (ranks := ranks) C n hBound hW
    (fun j hj => ⟨hwFree j hj⟩)
  have hq (j : ℕ) := resolutionSections_surjective C aug hExact hW hwFree' j
  refine ⟨W, hw, d', hn, fun j hj => ⟨k j hj⟩, fun j _ => hq j, ?_⟩
  intro j hj
  letI : Nonempty W := ⟨⟨x, hw⟩⟩
  haveI : Nontrivial (X.ringCatSheaf.obj.obj (op W)) := inferInstanceAs (Nontrivial Γ(X, W))
  let i : resolutionCycles C F (j + 1) ⟶ C.X (j + 1) := C.iCycles (j + 1)
  letI : Mono i := inferInstanceAs (Mono (C.iCycles (j + 1)))
  exact splitBasis_rank (k (j + 1) (Nat.succ_le_of_lt hj)) (k j (Nat.le_of_lt hj))
    (compatibleBasisOfFree (hwFree j hj)) i (resolutionProj C aug j)
      (sections_injective i (op W))
      (sections_exact _ (resolutionShortComplex_isKernel C aug j) (op W)) (hq j)

set_option maxHeartbeats 500000 in
private theorem resolutionCharts [IsIntegral X] [IsLocallyNoetherian X]
    (C : ChainComplex X.Modules ℕ) {F : X.Modules} [F.IsQuasicoherent]
    (aug : C.X 0 ≅ F) (hExact : ∀ j, C.ExactAt j) (hTF : IsTorsionFree F)
    (r : ℕ) (hRank : HasGenericRank F r) (n : ℕ)
    (hBound : ∀ j, n ≤ j → IsZero (C.X (j + 1))) (ranks : ℕ → ℕ)
    (hFree : ∀ j < n, HasLocalRank (C.X (j + 1)) (ranks j)) :
    ∃ (kr : ℕ → ℕ), kr 0 = r ∧ kr n = 0 ∧
      ∃ (σ : ∀ j < n, Fin (kr (j + 1)) ⊕ Fin (kr j) ≃ Fin (ranks j)),
        ∀ x : X, IsPrincipalIdealRing (X.presheaf.stalk x) →
          ∃ W : X.Opens, x ∈ W ∧
            Nonempty (ResolutionChart (fun j => C.X (j + 1)) (resolutionCycles C F)
              ranks kr n σ (fun j => C.iCycles (j + 1)) (resolutionProj C aug) (op W)) := by
  classical
  let kr := resolutionCycleRanks ranks n
  have hz : kr n = 0 := by simp [kr, resolutionCycleRanks]
  letI : IsPrincipalIdealRing (X.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (IsPrincipalIdealRing X.functionField)
  obtain ⟨W, hW, d, hdn, hd, _, hadd⟩ :=
    resolution_locally_split C aug hExact hTF n hBound ranks hFree (genericPoint X)
  have hkr := resolutionCycleRanks_unique ranks d n hdn hadd
  letI : Nonempty W := ⟨⟨genericPoint X, hW⟩⟩
  have h₀ : kr 0 = r := (hkr 0 (Nat.zero_le _)).symm.trans
    (compatibleBasis_genericRank hRank (hd 0 (Nat.zero_le _)).some)
  let σ (j : ℕ) (hj : j < n) : Fin (kr (j + 1)) ⊕ Fin (kr j) ≃ Fin (ranks j) := by
    apply Fintype.equivOfCardEq
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h₁ : d (j + 1) = kr (j + 1) := hkr (j + 1) (Nat.succ_le_of_lt hj)
    have h₂ : d j = kr j := hkr j (Nat.le_of_lt hj)
    rw [← h₁, ← h₂]
    exact hadd j hj
  refine ⟨kr, h₀, hz, σ, ?_⟩
  intro x hx
  letI := hx
  obtain ⟨V, hv, d', hd'n, hd', hp, hadd'⟩ :=
    resolution_locally_split C aug hExact hTF n hBound ranks hFree x
  have hkr' := resolutionCycleRanks_unique ranks d' n hd'n hadd'
  let b (j : ℕ) (hj : j ≤ n) : CompatibleBasis (resolutionCycles C F j) (kr j) (op V) := by
    have h : d' j = kr j := hkr' j hj
    rw [← h]
    exact (hd' j hj).some
  refine ⟨V, hv, ⟨chartOfSurjections b (fun j _ Z => ?_) (fun j _ Z => ?_) hp⟩⟩
  · let i : resolutionCycles C F (j + 1) ⟶ C.X (j + 1) := C.iCycles (j + 1)
    letI : Mono i := inferInstanceAs (Mono (C.iCycles (j + 1)))
    exact sections_injective i Z
  · exact sections_exact _ (resolutionShortComplex_isKernel C aug j) Z

end DeterminantFrames

end OMA

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace OMA.S_mo_453739 in
theorem OMA.solution : type_of% @OMA.S_mo_453739.main := by
  intro k _ X _ p _ _ _ F hFP r hTF hRank C aug hExact n hBound ranks hFree
  cases n with
  | zero => exact zeroResolution hRank C aug (hExact 0) (hBound 0 (Nat.le_refl _)) ranks
  | succ n =>
    classical
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : F.IsQuasicoherent :=
      SheafOfModules.IsQuasicoherent.mk (M := F)
        ⟨(SheafOfModules.IsFinitePresentation.exists_quasicoherentData (self := hFP) F).choose⟩
    let m := n + 1
    let E (j : ℕ) := C.X (j + 1)
    let K := resolutionCycles C F
    let i (j : ℕ) : K (j + 1) ⟶ E j := C.iCycles (j + 1)
    let q := resolutionProj C aug
    obtain ⟨kr, hkr, hz, σ, hc⟩ :=
      resolutionCharts C aug hExact hTF r hRank m hBound ranks hFree
    let I := {W : X.Opens // Nonempty (ResolutionChart E K ranks kr m σ i q (op W))}
    let A (a : I) : X.Opens := a.val
    let W : X.Opens := ⨆ a, A a
    have hW (x : X) (hx : IsPrincipalIdealRing (X.presheaf.stalk x)) : x ∈ W := by
      obtain ⟨V, hV, hchart⟩ := hc x hx
      exact Opens.mem_iSup.mpr ⟨⟨V, hchart⟩, hV⟩
    have hO (V : X.Opensᵒᵖ) : Function.Bijective (X.ringCatSheaf.obj.map (infRestr W V)) :=
      structure_hartogs p W hW V.unop
    let e := overlapDetIso hz A W le_rfl (fun a => a.property.some)
    have e' : (dual (dual (exterior F r))).over W ≅ (resolutionDet E ranks m).over W := by
      simpa only [K, resolutionCycles, hkr] using e
    exact ⟨extendIsoFromOver W (dual_hartogs W hO (dual (exterior F r)))
      (locallyTrivial_hartogs W hO (hasFrames_resolutionDet E ranks m hFree)) e'⟩
