import OMAStatements.S_mo_342149
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion

namespace OMA_Helpers

open CategoryTheory AlgebraicGeometry MvPolynomial

private abbrev R : Type := MvPolynomial (Fin 2) ℚ
private noncomputable abbrev xR : R := X 0
private noncomputable abbrev yR : R := X 1
private abbrev Rx : Type := Localization.Away xR
private abbrev Ry : Type := Localization.Away yR
private abbrev A : Type := Rx × Ry

private noncomputable abbrev S : Scheme.{0} := Spec (CommRingCat.of R)

private noncomputable abbrev xS : Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv xR
private noncomputable abbrev yS : Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv yR

private noncomputable abbrev Ux : S.Opens := S.basicOpen xS
private noncomputable abbrev Uy : S.Opens := S.basicOpen yS
private noncomputable abbrev U : S.Opens := Ux ⊔ Uy

private lemma Ux_eq : Ux = PrimeSpectrum.basicOpen xR :=
  AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of R) xR

private lemma Uy_eq : Uy = PrimeSpectrum.basicOpen yR :=
  AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of R) yR

private noncomputable abbrev Y : Scheme.{0} := U.toScheme
private noncomputable abbrev ι : Y ⟶ S := U.ι

private noncomputable def φ : R →+* A :=
  RingHom.prod (algebraMap R Rx) (algebraMap R Ry)

private noncomputable abbrev X_sch : Scheme.{0} := Spec (CommRingCat.of A)
private noncomputable def f₀ : X_sch ⟶ S := Spec.map (CommRingCat.ofHom φ)

private lemma range_f₀_subset_U : Set.range f₀ ⊆ Set.range ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨p, rfl⟩
  change f₀ p ∈ (Ux : Set S) ∪ (Uy : Set S)
  rw [Ux_eq, Uy_eq]
  by_contra h
  rw [Set.mem_union, not_or] at h
  have hx : xR ∈ (f₀ p).asIdeal := by
    by_contra hnot
    exact h.1 hnot
  have hy : yR ∈ (f₀ p).asIdeal := by
    by_contra hnot
    exact h.2 hnot
  have h10 : ((1 : Rx), (0 : Ry)) ∈ p.asIdeal := by
    have hmul : φ xR * (IsLocalization.Away.invSelf xR, (0 : Ry)) = ((1 : Rx), (0 : Ry)) := by
      ext
      · simp [φ, IsLocalization.Away.mul_invSelf]
      · simp [φ]
    rw [← hmul]
    exact p.asIdeal.mul_mem_right _ hx
  have h01 : ((0 : Rx), (1 : Ry)) ∈ p.asIdeal := by
    have hmul : φ yR * ((0 : Rx), IsLocalization.Away.invSelf yR) = ((0 : Rx), (1 : Ry)) := by
      ext
      · simp [φ]
      · simp [φ, IsLocalization.Away.mul_invSelf]
    rw [← hmul]
    exact p.asIdeal.mul_mem_right _ hy
  have h1 : (1 : A) ∈ p.asIdeal := by
    have hsum : ((1 : Rx), (0 : Ry)) + ((0 : Rx), (1 : Ry)) = (1 : A) := by
      ext <;> simp
    rw [← hsum]
    exact p.asIdeal.add_mem h10 h01
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private noncomputable def f : X_sch ⟶ Y :=
  IsOpenImmersion.lift ι f₀ range_f₀_subset_U

private lemma f_surjective : Function.Surjective f.base := by
  intro q
  have hqU : ι.base q ∈ (U : Set S) := by
    have : ι.base q ∈ Set.range ι := ⟨q, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have hqU' : (ι.base q : PrimeSpectrum R) ∈ (PrimeSpectrum.basicOpen xR : Set (PrimeSpectrum R)) ∪
      (PrimeSpectrum.basicOpen yR : Set (PrimeSpectrum R)) := by
    change ι.base q ∈ (Ux : Set S) ∪ (Uy : Set S) at hqU
    rwa [Ux_eq, Uy_eq] at hqU
  rcases hqU' with hqx | hqy
  · have hmem : (ι.base q : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap (algebraMap R Rx)) := by
      rw [PrimeSpectrum.localization_away_comap_range Rx xR]
      exact hqx
    rcases hmem with ⟨P, hP⟩
    let p : PrimeSpectrum A := PrimeSpectrum.comap (RingHom.fst Rx Ry) P
    refine ⟨p, ?_⟩
    apply ι.isOpenEmbedding.injective
    have hfac : f ≫ ι = f₀ := IsOpenImmersion.lift_fac ι f₀ range_f₀_subset_U
    have hbase : ι.base (f.base p) = f₀.base p := by
      have := congrArg (fun g : X_sch ⟶ S => g.base p) hfac
      exact this
    rw [hbase]
    apply PrimeSpectrum.ext
    ext r
    change φ r ∈ p.asIdeal ↔ r ∈ (ι.base q).asIdeal
    rw [← hP]
    rfl
  · have hmem : (ι.base q : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap (algebraMap R Ry)) := by
      rw [PrimeSpectrum.localization_away_comap_range Ry yR]
      exact hqy
    rcases hmem with ⟨P, hP⟩
    let p : PrimeSpectrum A := PrimeSpectrum.comap (RingHom.snd Rx Ry) P
    refine ⟨p, ?_⟩
    apply ι.isOpenEmbedding.injective
    have hfac : f ≫ ι = f₀ := IsOpenImmersion.lift_fac ι f₀ range_f₀_subset_U
    have hbase : ι.base (f.base p) = f₀.base p := by
      have := congrArg (fun g : X_sch ⟶ S => g.base p) hfac
      exact this
    rw [hbase]
    apply PrimeSpectrum.ext
    ext r
    change φ r ∈ p.asIdeal ↔ r ∈ (ι.base q).asIdeal
    rw [← hP]
    rfl

private lemma mvPoly_dvd_of_y_pow_mul {a b : R} {m n : ℕ}
    (h : yR ^ n * a = xR ^ m * b) : ∃ c : R, a = xR ^ m * c := by
  have hdeg : ∀ d ∈ a.support, m ≤ d 0 := by
    intro d hd
    have hcoeff_a : coeff d a ≠ 0 := mem_support_iff.mp hd
    let d' : Fin 2 →₀ ℕ := d + Finsupp.single 1 n
    have hL : coeff d' (yR ^ n * a) = coeff d a := by
      rw [yR, X_pow_eq_monomial, coeff_monomial_mul']
      have hle : Finsupp.single (1 : Fin 2) n ≤ d' := le_add_self
      rw [if_pos hle, one_mul, add_tsub_cancel_right]
    have hR : coeff d' (xR ^ m * b) =
        if Finsupp.single (0 : Fin 2) m ≤ d' then coeff (d' - Finsupp.single 0 m) b else 0 := by
      rw [xR, X_pow_eq_monomial, coeff_monomial_mul']
      simp
    rw [h, hR] at hL
    by_contra hlt
    have hnotle : ¬ (Finsupp.single (0 : Fin 2) m ≤ d') := by
      intro hle
      have := hle 0
      simp only [d', Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero] at this
      exact hlt this
    rw [if_neg hnotle] at hL
    exact hcoeff_a hL.symm
  refine ⟨∑ d ∈ a.support, monomial (d - Finsupp.single 0 m) (coeff d a), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [a.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hle : Finsupp.single (0 : Fin 2) m ≤ d := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [hdeg d hd]
    · simp [hi]
  rw [xR, X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hle]

private lemma isIso_ι_appTop : IsIso ι.appTop := by
  -- Show S.presheaf.map (homOfLE le_top).op : Γ(S, ⊤) → Γ(S, U) is bijective.
  have hres_bij : Function.Bijective (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
    let eTop : Γ(S, ⊤) ≃+* R := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
    have hxS_eval : eTop xS = xR := (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id_apply xR
    have hyS_eval : eTop yS = yR := (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id_apply yR
    have hxS_ne : xS ≠ 0 := by
      intro h0
      have := congrArg eTop h0
      rw [hxS_eval, map_zero] at this
      exact X_ne_zero 0 this
    have hyS_ne : yS ≠ 0 := by
      intro h0
      have := congrArg eTop h0
      rw [hyS_eval, map_zero] at this
      exact X_ne_zero 1 this
    have hxyS_ne : xS * yS ≠ 0 := by
      intro h0
      have := congrArg eTop h0
      rw [map_mul, hxS_eval, hyS_eval, map_zero] at this
      exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1) this
    have hUxy_eq : Ux ⊓ Uy = S.basicOpen (xS * yS) := by
      rw [Scheme.basicOpen_mul]
    have : IsDomain Γ(S, ⊤) := eTop.toMulEquiv.isDomain R
    have hLocX : IsLocalization.Away xS Γ(S, Ux) := (isAffineOpen_top S).isLocalization_basicOpen xS
    have hLocY : IsLocalization.Away yS Γ(S, Uy) := (isAffineOpen_top S).isLocalization_basicOpen yS
    have hLocXY : IsLocalization.Away (xS * yS) Γ(S, S.basicOpen (xS * yS)) :=
      (isAffineOpen_top S).isLocalization_basicOpen (xS * yS)
    let resU : Γ(S, ⊤) →+* Γ(S, U) := (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    change Function.Bijective resU
    constructor
    · intro r₁ r₂ hr
      have hrX : S.presheaf.map (homOfLE (le_sup_left : Ux ≤ U)).op (resU r₁) =
                 S.presheaf.map (homOfLE (le_sup_left : Ux ≤ U)).op (resU r₂) := congrArg _ hr
      have halg : algebraMap Γ(S, ⊤) Γ(S, Ux) r₁ = algebraMap Γ(S, ⊤) Γ(S, Ux) r₂ := by
        change S.presheaf.map (homOfLE (le_top : Ux ≤ ⊤)).op r₁ =
               S.presheaf.map (homOfLE (le_top : Ux ≤ ⊤)).op r₂
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hrX
        exact hrX
      exact IsLocalization.injective Γ(S, Ux)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hxS_ne)) halg
    · intro s
      let sx : Γ(S, Ux) := S.presheaf.map (homOfLE (le_sup_left : Ux ≤ U)).op s
      let sy : Γ(S, Uy) := S.presheaf.map (homOfLE (le_sup_right : Uy ≤ U)).op s
      obtain ⟨⟨a, ⟨_, ⟨m, rfl⟩⟩⟩, hsx⟩ := IsLocalization.surj (Submonoid.powers xS) sx
      obtain ⟨⟨b, ⟨_, ⟨n, rfl⟩⟩⟩, hsy⟩ := IsLocalization.surj (Submonoid.powers yS) sy
      let Uxy := S.basicOpen (xS * yS)
      have hUxy_le_x : Uxy ≤ Ux := by dsimp only [Uxy]; rw [← hUxy_eq]; exact inf_le_left
      have hUxy_le_y : Uxy ≤ Uy := by dsimp only [Uxy]; rw [← hUxy_eq]; exact inf_le_right
      let resX : Γ(S, Ux) →+* Γ(S, Uxy) := (S.presheaf.map (homOfLE hUxy_le_x).op).hom
      let resY : Γ(S, Uy) →+* Γ(S, Uxy) := (S.presheaf.map (homOfLE hUxy_le_y).op).hom
      have hsxy : resX sx = resY sy := by
        change (S.presheaf.map (homOfLE (le_sup_left : Ux ≤ U)).op ≫
                S.presheaf.map (homOfLE hUxy_le_x).op) s =
               (S.presheaf.map (homOfLE (le_sup_right : Uy ≤ U)).op ≫
                S.presheaf.map (homOfLE hUxy_le_y).op) s
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl
      have hresX_alg : ∀ r : Γ(S, ⊤), resX (algebraMap Γ(S, ⊤) Γ(S, Ux) r) = algebraMap Γ(S, ⊤) Γ(S, Uxy) r := by
        intro r
        change (S.presheaf.map (homOfLE (le_top : Ux ≤ ⊤)).op ≫ S.presheaf.map (homOfLE hUxy_le_x).op) r =
               S.presheaf.map (homOfLE (le_top : Uxy ≤ ⊤)).op r
        rw [← Functor.map_comp]
        rfl
      have hresY_alg : ∀ r : Γ(S, ⊤), resY (algebraMap Γ(S, ⊤) Γ(S, Uy) r) = algebraMap Γ(S, ⊤) Γ(S, Uxy) r := by
        intro r
        change (S.presheaf.map (homOfLE (le_top : Uy ≤ ⊤)).op ≫ S.presheaf.map (homOfLE hUxy_le_y).op) r =
               S.presheaf.map (homOfLE (le_top : Uxy ≤ ⊤)).op r
        rw [← Functor.map_comp]
        rfl
      have heqXY : algebraMap Γ(S, ⊤) Γ(S, Uxy) (yS ^ n * a) = algebraMap Γ(S, ⊤) Γ(S, Uxy) (xS ^ m * b) := by
        have h1 : resX sx * algebraMap Γ(S, ⊤) Γ(S, Uxy) (xS ^ m) = algebraMap Γ(S, ⊤) Γ(S, Uxy) a := by
          simpa [map_mul, hresX_alg] using congrArg resX hsx
        have h2 : resY sy * algebraMap Γ(S, ⊤) Γ(S, Uxy) (yS ^ n) = algebraMap Γ(S, ⊤) Γ(S, Uxy) b := by
          simpa [map_mul, hresY_alg] using congrArg resY hsy
        rw [map_mul, map_mul, ← h1, ← h2, hsxy]
        ring
      have hab : yS ^ n * a = xS ^ m * b :=
        IsLocalization.injective Γ(S, Uxy)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hxyS_ne)) heqXY
      have habR : yR ^ n * eTop a = xR ^ m * eTop b := by
        have := congrArg eTop hab
        simpa [hxS_eval, hyS_eval] using this
      obtain ⟨cR, hcR⟩ := mvPoly_dvd_of_y_pow_mul habR
      let c : Γ(S, ⊤) := eTop.symm cR
      have hc : a = xS ^ m * c := by
        apply eTop.injective
        simpa [hxS_eval, c] using hcR
      refine ⟨c, ?_⟩
      apply TopCat.Presheaf.IsSheaf.section_ext S.sheaf.property
      intro p hp
      rcases hp with hpx | hpy
      · refine ⟨Ux, le_sup_left, hpx, ?_⟩
        have hcx : algebraMap Γ(S, ⊤) Γ(S, Ux) c = sx := by
          have hmul : algebraMap Γ(S, ⊤) Γ(S, Ux) c * algebraMap Γ(S, ⊤) Γ(S, Ux) (xS ^ m) =
                      sx * algebraMap Γ(S, ⊤) Γ(S, Ux) (xS ^ m) := by
            rw [← map_mul, mul_comm c, ← hc, hsx]
          have hu : IsUnit (algebraMap Γ(S, ⊤) Γ(S, Ux) (xS ^ m)) :=
            IsLocalization.map_units (M := Submonoid.powers xS) Γ(S, Ux) ⟨xS ^ m, m, rfl⟩
          exact hu.mul_right_cancel hmul
        change (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
                S.presheaf.map (homOfLE (le_sup_left : Ux ≤ U)).op) c = sx
        rw [← Functor.map_comp]
        exact hcx
      · refine ⟨Uy, le_sup_right, hpy, ?_⟩
        have hcy : algebraMap Γ(S, ⊤) Γ(S, Uy) c = sy := by
          have hbc : yS ^ n * c = b := by
            have : xS ^ m * (yS ^ n * c) = xS ^ m * b := by
              calc xS ^ m * (yS ^ n * c) = yS ^ n * (xS ^ m * c) := by ring
                _ = yS ^ n * a := by rw [← hc]
                _ = xS ^ m * b := hab
            exact mul_left_cancel₀ (pow_ne_zero m hxS_ne) this
          have hmul : algebraMap Γ(S, ⊤) Γ(S, Uy) c * algebraMap Γ(S, ⊤) Γ(S, Uy) (yS ^ n) =
                      sy * algebraMap Γ(S, ⊤) Γ(S, Uy) (yS ^ n) := by
            rw [← map_mul, mul_comm c, hbc, hsy]
          have hu : IsUnit (algebraMap Γ(S, ⊤) Γ(S, Uy) (yS ^ n)) :=
            IsLocalization.map_units (M := Submonoid.powers yS) Γ(S, Uy) ⟨yS ^ n, n, rfl⟩
          exact hu.mul_right_cancel hmul
        change (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
                S.presheaf.map (homOfLE (le_sup_right : Uy ≤ U)).op) c = sy
        rw [← Functor.map_comp]
        exact hcy
  have hIsoRes : IsIso (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hres_bij
  have hU_eq : U.ι ''ᵁ ⊤ = U := by
    ext p
    simp
  rw [U.ι_appTop]
  have hmap : S.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op =
      S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ S.presheaf.map (eqToHom hU_eq).op := by
    rw [← Functor.map_comp]
    rfl
  change IsIso (S.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op)
  rw [hmap]
  infer_instance

private lemma not_isAffine_Y : ¬ IsAffine Y := by
  intro hAff
  have hIsoApp : IsIso ι.appTop := isIso_ι_appTop
  have hNat : ι ≫ S.toSpecΓ = Y.toSpecΓ ≫ Spec.map ι.appTop := Scheme.toSpecΓ_naturality ι
  have hIsoComp : IsIso (ι ≫ S.toSpecΓ) := by
    rw [hNat]
    infer_instance
  have hIsoι : IsIso ι := IsIso.of_isIso_comp_right ι S.toSpecΓ
  let origin : PrimeSpectrum R :=
    ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)),
     RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin 2 → ℚ))⟩
  have hsurj : Function.Surjective ι.base :=
    (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map ι)).2
  rcases hsurj origin with ⟨q, hq⟩
  have hmem : origin ∈ (U : Set S) := by
    rw [← Scheme.Opens.range_ι]
    exact ⟨q, hq⟩
  have hmem' : origin ∈ (PrimeSpectrum.basicOpen xR : Set (PrimeSpectrum R)) ∪
      (PrimeSpectrum.basicOpen yR : Set (PrimeSpectrum R)) := by
    change origin ∈ (Ux : Set S) ∪ (Uy : Set S) at hmem
    rwa [Ux_eq, Uy_eq] at hmem
  rcases hmem' with hx | hy
  · apply hx
    simp [origin, xR]
  · apply hy
    simp [origin, yR]

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342149.main) := by
  intro h
  have hAffX : AlgebraicGeometry.IsAffine OMA_Helpers.X_sch := inferInstance
  have hSepY : AlgebraicGeometry.Scheme.IsSeparated OMA_Helpers.Y := by
    refine ⟨?_⟩
    have hcomp : CategoryTheory.Limits.terminal.from OMA_Helpers.Y =
        CategoryTheory.CategoryStruct.comp OMA_Helpers.ι (CategoryTheory.Limits.terminal.from OMA_Helpers.S) :=
      (CategoryTheory.Limits.terminal.comp_from OMA_Helpers.ι).symm
    rw [hcomp]
    infer_instance
  have hAffF : AlgebraicGeometry.IsAffineHom OMA_Helpers.f := by
    have hfac : CategoryTheory.CategoryStruct.comp OMA_Helpers.f OMA_Helpers.ι = OMA_Helpers.f₀ :=
      AlgebraicGeometry.IsOpenImmersion.lift_fac OMA_Helpers.ι OMA_Helpers.f₀ OMA_Helpers.range_f₀_subset_U
    have hAffComp : AlgebraicGeometry.IsAffineHom
        (CategoryTheory.CategoryStruct.comp OMA_Helpers.f OMA_Helpers.ι) := by
      rw [hfac]
      infer_instance
    exact AlgebraicGeometry.IsAffineHom.of_comp OMA_Helpers.f OMA_Helpers.ι
  exact OMA_Helpers.not_isAffine_Y (h OMA_Helpers.X_sch OMA_Helpers.Y OMA_Helpers.f hAffX hSepY hAffF OMA_Helpers.f_surjective)
