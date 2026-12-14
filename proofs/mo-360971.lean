import OMAStatements.S_mo_360971

/- Crux: For every universe-u scheme X with IsNoetherian X and IsQuasiProjective X,
and every quasi-coherent sheaf F of O_X-modules, there are a locally free sheaf L
of O_X-modules and a morphism p : L ⟶ F which is an epimorphism in X.Modules.
Choose an affine cover from projective basic opens and clear denominators
to extend its generating sections to maps from twists of the structure sheaf. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_360971
open Opposite TopologicalSpace

universe u

section ProjectiveCharts

open HomogeneousLocalization

noncomputable section

private abbrev grading (R : CommRingCat.{u}) (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

local instance (R : CommRingCat.{u}) (n : ℕ) : GradedAlgebra (grading R n) :=
  MvPolynomial.gradedAlgebra

private abbrev coord {R : CommRingCat.{u}} {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R := MvPolynomial.X i

set_option maxHeartbeats 1000000 in
private theorem coord_mem (R : CommRingCat.{u}) (n : ℕ) (i : Fin (n + 1)) :
    coord (R := R) i ∈ grading R n 1 := MvPolynomial.isHomogeneous_X _ _

private abbrev chart (R : CommRingCat.{u}) (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpace R n).Opens := Proj.basicOpen (grading R n) (coord i)

set_option maxHeartbeats 1000000 in
private theorem chart_cover (R : CommRingCat.{u}) (n : ℕ) :
    ⨆ i, chart R n i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro p hp
  change p ∈ MvPolynomial.idealOfVars _ _
  have h0 : MvPolynomial.homogeneousComponent 0 p = 0 := by
    rw [← MvPolynomial.decomposition.decompose'_apply]
    exact (HomogeneousIdeal.mem_irrelevant_iff (grading R n) p).mp hp
  have hc : p.coeff 0 = 0 := by
    rw [MvPolynomial.homogeneousComponent_zero] at h0
    exact MvPolynomial.C_injective _ _ (h0.trans (map_zero _).symm)
  rw [← pow_one (MvPolynomial.idealOfVars _ _), MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  have : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx))
  simpa [this] using hc

variable {R : CommRingCat.{u}} {n d : ℕ} {I : Type u}
variable (f : I → MvPolynomial (Fin (n + 1)) R)
variable (hf : ∀ i, f i ∈ grading R n d) (hd : 0 < d)

private abbrev homChart (i : I) : (projectiveSpace R n).Opens :=
  Proj.basicOpen (grading R n) (f i)

private noncomputable def chartRatio (i j : I) :
    Γ(projectiveSpace R n, homChart f i) :=
  Proj.awayToSection (grading R n) (f i)
    (Away.isLocalizationElem (hf i) (hf j))

set_option maxHeartbeats 1000000 in
include hd in
private theorem chart_inf (i j : I) :
    (projectiveSpace R n).basicOpen (chartRatio f hf i j) = homChart f i ⊓ homChart f j := by
  let t := Away.isLocalizationElem (hf i) (hf j)
  let e := Proj.basicOpenIsoSpec (grading R n) (f i) (hf i) hd
  let g₀ : Spec _ ⟶ projectiveSpace R n := e.inv ≫ (homChart f i).ι
  haveI : IsOpenImmersion g₀ := Proj.instIsOpenImmersionAwayι _ _ _ _
  have hr : g₀.opensRange = homChart f i := Proj.opensRange_awayι _ _ _ _
  have hp : g₀ ⁻¹ᵁ homChart f j = PrimeSpectrum.basicOpen t :=
    Proj.awayι_preimage_basicOpen (grading R n)
      (hf i) hd (hf j) hd
  have hb : e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen t =
      (homChart f i).ι ⁻¹ᵁ (projectiveSpace R n).basicOpen (chartRatio f hf i j) := by
    let g : (homChart f i).toScheme ⟶ Spec Γ(projectiveSpace R n, homChart f i) :=
      (homChart f i).toSpecΓ
    let a : CommRingCat.of (Away (grading R n) (f i)) ⟶
        Γ(projectiveSpace R n, homChart f i) := Proj.awayToSection (grading R n) (f i)
    let D : (Spec (CommRingCat.of (Away (grading R n) (f i)))).Opens := PrimeSpectrum.basicOpen t
    change (g ≫ Spec.map a) ⁻¹ᵁ D = _
    calc
      _ = g ⁻¹ᵁ (Spec.map a ⁻¹ᵁ D) := Scheme.Hom.comp_preimage g (Spec.map a) D
      _ = g ⁻¹ᵁ (PrimeSpectrum.basicOpen (a.hom t)) :=
        congrArg (fun V => g ⁻¹ᵁ V) (SpecMap_preimage_basicOpen a t)
      _ = _ := (homChart f i).toSpecΓ_preimage_basicOpen (chartRatio f hf i j)
  have he : g₀ ⁻¹ᵁ (projectiveSpace R n).basicOpen (chartRatio f hf i j) = PrimeSpectrum.basicOpen t := by
    change (e.inv ≫ (homChart f i).ι) ⁻¹ᵁ _ = _
    calc
      _ = e.inv ⁻¹ᵁ ((homChart f i).ι ⁻¹ᵁ _) := Scheme.Hom.comp_preimage e.inv (homChart f i).ι _
      _ = e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen t) := congrArg _ hb.symm
      _ = (e.inv ≫ e.hom) ⁻¹ᵁ (PrimeSpectrum.basicOpen t) :=
        (Scheme.Hom.comp_preimage e.inv e.hom (PrimeSpectrum.basicOpen t)).symm
      _ = _ := congrArg (fun g => g ⁻¹ᵁ (PrimeSpectrum.basicOpen t)) e.inv_hom_id
  let V := (projectiveSpace R n).basicOpen (chartRatio f hf i j)
  change V = homChart f i ⊓ homChart f j
  calc
    V = g₀.opensRange ⊓ V := by rw [hr, inf_eq_right.mpr ((projectiveSpace R n).basicOpen_le _)]
    _ = g₀.opensFunctor.obj (g₀ ⁻¹ᵁ V) := (g₀.image_preimage_eq_opensRange_inf V).symm
    _ = g₀.opensFunctor.obj (g₀ ⁻¹ᵁ homChart f j) := by rw [show g₀ ⁻¹ᵁ V = _ from he, ← hp]
    _ = homChart f i ⊓ homChart f j := by rw [g₀.image_preimage_eq_opensRange_inf, hr]

private abbrev pulledChart {X : Scheme.{u}} (ι : X ⟶ projectiveSpace R n) (i : I) : X.Opens :=
  ι ⁻¹ᵁ homChart f i

private def pulledRatio {X : Scheme.{u}} (ι : X ⟶ projectiveSpace R n) (i j : I) : Γ(X, pulledChart f ι i) :=
  ι.app (homChart f i) (chartRatio f hf i j)

set_option maxHeartbeats 1000000 in
include hd in
private theorem pulledChart_inf {X : Scheme.{u}} (ι : X ⟶ projectiveSpace R n) (i j : I) :
    X.basicOpen (pulledRatio f hf ι i j) = pulledChart f ι i ⊓ pulledChart f ι j := by
  rw [pulledRatio, ← Scheme.preimage_basicOpen, chart_inf f hf hd, Scheme.Hom.preimage_inf]

private abbrev sectionRes {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    Γ(X, V) ⟶ Γ(X, U) :=
  X.presheaf.map (homOfLE h).op

set_option maxHeartbeats 1000000 in
private theorem chartRatio_cocycle (i j k : I) {W : (projectiveSpace R n).Opens}
    (hi : W ≤ homChart f i) (hj : W ≤ homChart f j) :
    sectionRes hi (chartRatio f hf i j) * sectionRes hj (chartRatio f hf j k) =
      sectionRes hi (chartRatio f hf i k) := by
  change Subtype.mk _ _ = Subtype.mk _ _
  apply Subtype.ext
  funext x
  letI : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  change (_ : Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) = _
  have hval (a b : I) (h : W ≤ homChart f a) :
      ((sectionRes h (chartRatio f hf a b)).val x).val =
        Localization.mk (f b ^ d)
          ((⟨f a, h x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) ^ d) := by
    change ((sectionRes h (chartRatio f hf a b)).val x).val = _
    rw [show (sectionRes h (chartRatio f hf a b)).val x =
      (chartRatio f hf a b).val ⟨x.1, h x.2⟩ from rfl]
    change (((ProjectiveSpectrum.Proj.awayToSection (grading R n) (f a)).1
      (Away.isLocalizationElem (hf a) (hf b))).val
        ⟨x.1, h x.2⟩).val = _
    rw [ProjectiveSpectrum.Proj.awayToSection_apply]
    simp [Localization.mk_eq_mk', IsLocalization.map_mk']
    exact congrArg (IsLocalization.mk' _ (f b ^ d)) (Subtype.ext (by simp))
  change (((sectionRes hi (chartRatio f hf i j)).val x) *
    ((sectionRes hj (chartRatio f hf j k)).val x)).val = ((sectionRes hi (chartRatio f hf i k)).val x).val
  rw [HomogeneousLocalization.val_mul, hval, hval, hval, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_assoc, mul_left_comm, mul_comm]⟩

set_option maxHeartbeats 1000000 in
private theorem chartRatio_refl (i : I) :
    chartRatio f hf i i = 1 := by
  have h : Away.isLocalizationElem (hf i) (hf i) = 1 := by
    apply (HomogeneousLocalization.ext_iff_val _ _).mpr
    rw [HomogeneousLocalization.val_one, Away.val_mk, Localization.mk_eq_mk']
    simpa using (IsLocalization.mk'_self (Localization (Submonoid.powers (f i)))
      (⟨f i, Submonoid.mem_powers _⟩ : Submonoid.powers (f i)))
  exact (congrArg (fun x => (Proj.awayToSection (grading R n) (f i)).hom x) h).trans
    (map_one (Proj.awayToSection (grading R n) (f i)).hom)

set_option maxHeartbeats 1000000 in
private theorem pulledRatio_refl {X : Scheme.{u}} (ι : X ⟶ projectiveSpace R n) (i : I) : pulledRatio f hf ι i i = 1 := by
  rw [pulledRatio, chartRatio_refl, map_one]

set_option maxHeartbeats 1000000 in
private theorem pulledRatio_cocycle {X : Scheme.{u}} (ι : X ⟶ projectiveSpace R n) (i j k : I) {W : X.Opens}
    (hi : W ≤ pulledChart f ι i) (hj : W ≤ pulledChart f ι j) :
    sectionRes hi (pulledRatio f hf ι i j) * sectionRes hj (pulledRatio f hf ι j k) =
      sectionRes hi (pulledRatio f hf ι i k) := by
  let V := homChart f i ⊓ homChart f j
  have hW : W ≤ ι ⁻¹ᵁ V := by
    change W ≤ ι ⁻¹ᵁ (homChart f i ⊓ homChart f j)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf hi hj
  have hc := chartRatio_cocycle f hf i j k (W := V) inf_le_left inf_le_right
  have hn (a b : I) (ha : V ≤ homChart f a) (ha' : W ≤ pulledChart f ι a) :
      (ι.appLE V W hW) (sectionRes ha (chartRatio f hf a b)) =
        sectionRes ha' (pulledRatio f hf ι a b) := by
    change (sectionRes ha ≫ ι.appLE V W hW) (chartRatio f hf a b) =
      (ι.appLE (homChart f a) W ha') (chartRatio f hf a b)
    unfold sectionRes
    rw [Scheme.Hom.map_appLE]
  apply_fun (ι.appLE V W hW) at hc
  simpa only [map_mul, hn i j inf_le_left hi, hn j k inf_le_right hj, hn i k inf_le_left hi]
    using hc


set_option maxHeartbeats 1200000 in
include hf hd in
private theorem affinePulledChart {X : Scheme.{u}}
    (ι : X ⟶ projectiveSpace R n) [IsImmersion ι] (i : I)
    (h : homChart f i ≤ ι.coborderRange) : IsAffineOpen (pulledChart f ι i) := by
  let V := homChart f i
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ (hf i) hd
  let a := ι.coborderRange.ι
  have ha : IsAffineOpen (a ⁻¹ᵁ V) := hV.preimage_of_isOpenImmersion a (by simpa [a] using h)
  change IsAffineOpen (ι ⁻¹ᵁ V)
  rw [← ι.liftCoborder_ι, Scheme.Hom.comp_preimage]
  exact ha.preimage ι.liftCoborder

set_option maxHeartbeats 1200000 in
private theorem refinedCharts {X : Scheme.{u}} [IsNoetherian X]
    (ι : X ⟶ projectiveSpace R n) [IsImmersion ι] :
    ∃ (J : Type u) (_ : Finite J) (e : ℕ) (_ : 0 < e)
      (g : J → MvPolynomial (Fin (n + 1)) R)
      (_ : ∀ i, g i ∈ grading R n e),
      IsOpenCover (pulledChart g ι) ∧ ∀ i, homChart g i ≤ ι.coborderRange := by
  classical
  have hlocal (x : X) : ∃ (e : ℕ) (g : MvPolynomial (Fin (n + 1)) R),
      0 < e ∧ g ∈ grading R n e ∧
        ι x ∈ Proj.basicOpen (grading R n) g ∧
          Proj.basicOpen (grading R n) g ≤ ι.coborderRange := by
    have hx : ι x ∈ ι.coborderRange := subset_coborder (Set.mem_range_self x)
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hxa, ha⟩ := (Proj.isBasis_basicOpen (grading R n)).exists_subset_of_mem_open
      hx ι.coborderRange.isOpen
    rw [Proj.basicOpen_eq_iSup_proj] at hxa
    obtain ⟨e, he⟩ := Opens.mem_iSup.mp hxa
    have hf : ι x ∈ (⨆ i, chart R n i) := by rw [chart_cover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hf
    let b := GradedRing.proj (grading R n) e a
    have hb : b ∈ grading R n e := (DirectSum.decompose (grading R n) a e).2
    refine ⟨e + 1, b * coord i, Nat.zero_lt_succ _, SetLike.mul_mem_graded hb (coord_mem R n i), ?_, ?_⟩
    · rw [Proj.basicOpen_mul]
      exact ⟨he, hi⟩
    · rw [Proj.basicOpen_mul]
      exact inf_le_left.trans ((le_iSup (fun e => Proj.basicOpen (grading R n)
        (GradedRing.proj (grading R n) e a)) e).trans (by rwa [← Proj.basicOpen_eq_iSup_proj]))
  choose e a he ha hx hc using hlocal
  let U (x : X) := ι ⁻¹ᵁ Proj.basicOpen (grading R n) (a x)
  have hu : (Set.univ : Set X) ⊆ ⋃ x : X, (U x : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (U x : Set X)) (fun x => (U x).isOpen) hu
  let D : ℕ := s.prod e
  have hD : 0 < D := Finset.prod_pos fun i _ => he i
  let g (i : s) := a i ^ (D / e i)
  have hrs (i : s) : D / e i * e i = D := Nat.div_mul_cancel (Finset.dvd_prod_of_mem e i.2)
  have hg (i : s) : g i ∈ grading R n D := by
    have h := SetLike.pow_mem_graded (D / e i) (ha i)
    rw [smul_eq_mul, hrs i] at h
    exact h
  have hpow (i : s) : 0 < D / e i := by
    by_contra! h
    have hEq := hrs i
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hEq
    exact (Nat.ne_of_gt hD) hEq.symm
  have eq (i : s) : homChart g i = Proj.basicOpen (grading R n) (a i) :=
    Proj.basicOpen_pow (grading R n) (a i) (D / e i) (hpow i)
  refine ⟨s, s.finite_toSet, D, hD, g, hg, ?_, fun i => (eq i).trans_le (hc i)⟩
  rw [IsOpenCover]
  apply top_le_iff.mp
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hsi, hxi⟩ := Set.mem_iUnion.mp hi
  refine Opens.mem_iSup.mpr ⟨⟨i, hsi⟩, ?_⟩
  change x ∈ ι ⁻¹ᵁ homChart g ⟨i, hsi⟩
  rw [eq]
  exact hxi

end
end ProjectiveCharts


noncomputable section

private abbrev ringRes {X : Scheme.{u}} {V W : X.Opens} (h : W ≤ V) :
    Γ(X, V) ⟶ Γ(X, W) :=
  X.presheaf.map (homOfLE h).op

private abbrev modRes {X : Scheme.{u}} (F : X.Modules) {V W : X.Opens} (h : W ≤ V) :
    Γ(F, V) → Γ(F, W) :=
  F.presheaf.map (homOfLE h).op

private theorem ringRes_trans {X : Scheme.{u}} {U V W : X.Opens}
    (h : U ≤ V) (g : V ≤ W) (r : Γ(X, W)) :
    ringRes h (ringRes g r) = ringRes (h.trans g) r := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private theorem modRes_trans {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
    (h : U ≤ V) (g : V ≤ W) (s : Γ(F, W)) :
    modRes F h (modRes F g s) = modRes F (h.trans g) s := by
  exact ((PresheafOfModules.map_comp_apply F.val (homOfLE g).op (homOfLE h).op s).symm).trans
    (PresheafOfModules.congr_map_apply F.val (Subsingleton.elim _ _) s)

private theorem modRes_smul {X : Scheme.{u}} (F : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (r : Γ(X, V)) (s : Γ(F, V)) :
    modRes F h (r • s) = ringRes h r • modRes F h s :=
  PresheafOfModules.map_smul F.val (homOfLE h).op r s

private theorem modRes_self {X : Scheme.{u}} (F : X.Modules) (U : X.Opens) (s : Γ(F, U)) :
    modRes F (le_refl U) s = s := by
  change F.presheaf.map (𝟙 (op U)) s = s
  simp

private theorem modRes_sub {X : Scheme.{u}} (F : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (s t : Γ(F, V)) : modRes F h (s - t) = modRes F h s - modRes F h t :=
  map_sub (F.presheaf.map (homOfLE h).op).hom s t

set_option maxHeartbeats 1500000 in
private theorem extendTwistedSection {X : Scheme.{u}} {I : Type u} [Finite I]
    (U : I → X.Opens) (r : ∀ i j, Γ(X, U i))
    (refl : ∀ i, r i i = 1)
    (cocycle : ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
      ringRes hi (r i j) * ringRes hj (r j k) = ringRes hi (r i k))
    (F : X.Modules) (k : I) (s : Γ(F, U k))
    (lift : ∀ i, ∃ (n : ℕ) (t : Γ(F, U i)),
      modRes F inf_le_left t =
        ringRes (W := U i ⊓ U k) inf_le_left (r i k) ^ n • modRes F inf_le_right s)
    (kill : ∀ i j (z : Γ(F, U i ⊓ U j)), modRes F (W := U i ⊓ U j ⊓ U k) inf_le_left z = 0 →
      ∃ m : ℕ, ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ m • z = 0) :
    ∃ (n : ℕ) (t : ∀ i, Γ(F, U i)), t k = s ∧ ∀ i j,
      modRes F (W := U i ⊓ U j) inf_le_left (t i) =
        ringRes (W := U i ⊓ U j) inf_le_left (r i j) ^ n • modRes F inf_le_right (t j) := by
  classical
  choose a y hy using lift
  let N := ⨆ i, a i
  let v (i : I) := r i k ^ (N - a i) • y i
  have hv (i : I) : modRes F (W := U i ⊓ U k) inf_le_left (v i) =
      ringRes (W := U i ⊓ U k) inf_le_left (r i k) ^ N • modRes F inf_le_right s := by
    have ha : a i ≤ N := le_ciSup (Finite.bddAbove_range a) i
    dsimp only [v]
    rw [modRes_smul, map_pow, hy, ← mul_smul, ← pow_add, Nat.sub_add_cancel ha]
  have v_at_k : v k = s := by
    have h (W : X.Opens) (e : W = U k) (hW : W ≤ U k) :
        modRes F hW (v k) = modRes F hW s → v k = s := by
      subst W
      intro he
      simpa only [modRes_self] using he
    apply h (U k ⊓ U k) (inf_idem (U k)) inf_le_left
    simpa [refl] using hv k
  let d (i j : I) : Γ(F, U i ⊓ U j) :=
    modRes F inf_le_left (v i) -
      ringRes (W := U i ⊓ U j) inf_le_left (r i j) ^ N •
        modRes F (W := U i ⊓ U j) inf_le_right (v j)
  have hzero (i j : I) : modRes F (W := U i ⊓ U j ⊓ U k) inf_le_left (d i j) = 0 := by
    let W := U i ⊓ U j ⊓ U k
    have wi : W ≤ U i := inf_le_left.trans inf_le_left
    have wj : W ≤ U j := inf_le_left.trans inf_le_right
    have wk : W ≤ U k := inf_le_right
    have h (l : I) (hl : W ≤ U l) : modRes F hl (v l) =
        ringRes hl (r l k) ^ N • modRes F wk s := by
      have a := congrArg (modRes F (le_inf hl wk)) (hv l)
      simpa only [modRes_smul, map_pow, ringRes_trans, modRes_trans] using a
    have left : modRes F (W := W) inf_le_left (modRes F (W := U i ⊓ U j) inf_le_left (v i)) =
        ringRes wi (r i k) ^ N • modRes F wk s :=
      (modRes_trans F inf_le_left inf_le_left _).trans (h i wi)
    have right : modRes F (W := W) inf_le_left
        (ringRes (W := U i ⊓ U j) inf_le_left (r i j) ^ N •
          modRes F (W := U i ⊓ U j) inf_le_right (v j)) =
        ringRes wi (r i k) ^ N • modRes F wk s := by
      calc
        _ = ringRes wi (r i j) ^ N • modRes F wj (v j) := by
          rw [modRes_smul, map_pow, ringRes_trans, modRes_trans]
        _ = _ := by rw [h j wj, ← mul_smul, ← mul_pow, cocycle i j k W wi wj]
    change modRes F (W := W) inf_le_left (d i j) = 0
    dsimp only [d]
    rw [modRes_sub, left, right, sub_self]
  choose m hm using fun i j => kill i j (d i j) (hzero i j)
  let K := ⨆ i : I, ⨆ j : I, m i j
  have heq (i j : I) : ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ K •
      modRes F (W := U i ⊓ U j) inf_le_left (v i) =
        ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ K •
          (ringRes (W := U i ⊓ U j) inf_le_left (r i j) ^ N •
            modRes F inf_le_right (v j)) := by
    have hb : m i j ≤ K := le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (Finite.bddAbove_range _) j)
    have eqzero : ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ K • d i j = 0 := by
      calc
        _ = ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ (K - m i j + m i j) • d i j :=
          congrArg (fun l : ℕ => ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ l • d i j)
            (Nat.sub_add_cancel hb).symm
        _ = 0 := by rw [pow_add, mul_smul, hm, smul_zero]
    dsimp only [d] at eqzero
    exact sub_eq_zero.mp (by rwa [smul_sub] at eqzero)
  refine ⟨N + K, fun i => r i k ^ K • v i, by simp [refl, v_at_k], ?_⟩
  intro i j
  simp only [modRes_smul, map_pow]
  rw [heq i j, ← mul_smul, ← mul_smul]
  congr 1
  rw [pow_add, mul_assoc, ← mul_pow,
    cocycle i j k (U i ⊓ U j) inf_le_left inf_le_right, mul_comm]


set_option maxHeartbeats 1000000 in
private theorem affineBasicClearing {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    (∀ s : Γ(F, X.basicOpen r), ∃ (n : ℕ) (t : Γ(F, U)),
      modRes F (X.basicOpen_le r) t = ringRes (X.basicOpen_le r) r ^ n • s) ∧
    (∀ t : Γ(F, U), modRes F (X.basicOpen_le r) t = 0 → ∃ n : ℕ, r ^ n • t = 0) := by
  let g := hU.fromSpec
  let G := F.restrict g
  let V : (Spec Γ(X, U)).Opens := PrimeSpectrum.basicOpen r
  have ht : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hv : g ''ᵁ V = X.basicOpen r := hU.fromSpec_image_basicOpen _
  let e (W : (Spec Γ(X, U)).Opens) (Q : X.Opens) (h : g ''ᵁ W = Q) :
      Γ(G, W) ≅ Γ(F, Q) :=
    F.restrictAppIso g W ≪≫ F.presheaf.mapIso (eqToIso h.symm).op
  let a := e ⊤ U ht
  let b := e V (X.basicOpen r) hv
  have hres (s : Γ(G, ⊤)) : b.hom (modRes G le_top s) = modRes F (X.basicOpen_le r) (a.hom s) := by
    have hmap : G.presheaf.map V.leTop.op ≫ b.hom =
        a.hom ≫ F.presheaf.map (homOfLE (X.basicOpen_le r)).op := by
      change (F.restrict g).presheaf.map V.leTop.op ≫ (F.restrictAppIso g V).hom ≫
        F.presheaf.map (eqToHom hv.symm).op = ((F.restrictAppIso g ⊤).hom ≫
        F.presheaf.map (eqToHom ht.symm).op) ≫ F.presheaf.map (homOfLE (X.basicOpen_le r)).op
      rw [F.map_restrictAppIso_hom_assoc (f := g) V.leTop.op, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 2
    exact congrArg (fun k : Γ(G, ⊤) ⟶ Γ(F, X.basicOpen r) => k s) hmap
  have hsmul (W : (Spec Γ(X, U)).Opens) (Q : X.Opens) (h : g ''ᵁ W = Q)
      (hle : Q ≤ U) (c : Γ(X, U)) (s : Γ(G, W)) :
      (e W Q h).hom (c • s) = ringRes hle c • (e W Q h).hom s := by
    have hW : W ≤ g ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]; exact le_top
    have hc : g.appLE U W hW c = (Spec Γ(X, U)).presheaf.map W.leTop.op ((Scheme.ΓSpecIso Γ(X, U)).inv c) := by
      unfold Scheme.Hom.appLE
      rw [hU.fromSpec_app_self]
      rw [Category.assoc, ← Functor.map_comp, ← op_comp]
      rfl
    rw [Scheme.Modules.smul_Spec_def, ← hc]
    change F.presheaf.map (eqToHom h.symm).op
        ((F.restrictAppIso g W).hom (g.appLE U W hW c • s)) =
      ringRes hle c • F.presheaf.map (eqToHom h.symm).op ((F.restrictAppIso g W).hom s)
    have hs := F.smul_restrictAppIso_hom_apply (f := g) W (g.appLE U W hW c) s
    change (F.restrictAppIso g W).hom (g.appLE U W hW c • s) =
      (g.appIso W).inv (g.appLE U W hW c) • (F.restrictAppIso g W).hom s at hs
    rw [hs, F.map_smul (eqToHom h.symm)]
    have hcomm := g.appLE_appIso_inv_apply hW c
    rw [hcomm]
    congr 1
    unfold ringRes
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    rfl
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing G).1
    ((isQuasicoherent_iff_isIso_fromTildeΓ G).1 inferInstance) r
  let φ := ((modulesSpecToSheaf.obj G).obj.map V.leTop.op).hom
  have hφ : IsLocalizedModule.Away r φ := hloc
  constructor
  · intro s
    obtain ⟨n, t, hn⟩ := hφ.surj φ r (b.inv s)
    refine ⟨n, a.hom t, ?_⟩
    have H := congrArg (fun x : Γ(G, V) => b.hom x) hn.symm
    change b.hom (modRes G le_top t) = b.hom (r ^ n • b.inv s) at H
    rw [hres t] at H
    change _ = (e V _ hv).hom (r ^ n • (e V _ hv).inv s) at H
    rwa [hsmul V _ hv (X.basicOpen_le r), map_pow, Iso.inv_hom_id_apply] at H
  · intro t ht'
    have hg : φ (a.inv t) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso b.hom).1
      change b.hom (modRes G le_top (a.inv t)) = b.hom (0 : Γ(G, V))
      simpa only [hres, Iso.inv_hom_id_apply, map_zero] using ht'
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq r (show φ (a.inv t) = φ 0 by rwa [map_zero])
    refine ⟨n, ?_⟩
    have H := congrArg (fun x : Γ(G, ⊤) => a.hom x) hn
    change (e ⊤ U ht).hom (r ^ n • (e ⊤ U ht).inv t) =
      (e ⊤ U ht).hom (r ^ n • (0 : Γ(G, ⊤))) at H
    have hid (a : Γ(X, U)) : ringRes (le_refl U) a = a := by
      change X.presheaf.map (𝟙 (op U)) a = a
      simp
    simpa only [smul_zero, hsmul ⊤ U ht (le_refl U), map_zero, hid,
      Iso.inv_hom_id_apply] using H


set_option maxHeartbeats 1200000 in
private def affineGenerators {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) : (F.over U).GeneratingSections := by
  let G := Scheme.Modules.restrictFunctor hU.fromSpec
  let A := G.obj F
  haveI : A.IsQuasicoherent := inferInstance
  letI hIso : IsIso A.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ A).1 inferInstance
  let Q := (moduleSpecΓFunctor (R := Γ(X, U))).obj A
  let P : A.Presentation := by
    refine @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ A A.fromTildeΓ hIso ?_
    exact presentationTilde Q .univ (by simp) _ (Submodule.span_eq _)
  let T := Scheme.Modules.restrictFunctor hU.isoSpec.hom
  let e : G ⋙ T ≅ Scheme.Modules.restrictFunctor U.ι :=
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).symm ≪≫
      Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec
  let E := Scheme.Modules.overEquiv U
  letI : PreservesColimitsOfSize.{u,u} T :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor hU.isoSpec.hom))
  letI : PreservesColimitsOfSize.{u,u} E.inverse := inferInstance
  letI hCol : PreservesColimitsOfSize.{u,u} (T ⋙ E.inverse) := inferInstance
  let η : (T ⋙ E.inverse).obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
    E.inverse.mapIso (Scheme.Modules.restrictUnitIso _) ≪≫
      U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf
  let e' : (T ⋙ E.inverse).obj A ≅ F.over U :=
    E.inverse.mapIso (e.app F) ≪≫
      E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app F).symm ≪≫
      (E.unitIso.app _).symm
  let p : ((T ⋙ E.inverse).obj A).Presentation :=
    @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P (T ⋙ E.inverse) hCol η.symm
  exact (SheafOfModules.Presentation.ofIsIso e'.hom p).generators


set_option maxHeartbeats 1000000 in
private theorem glueProducts {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)
    (hU : ⨆ i, U i = ⊤) (r : ∀ i j, Γ(X, U i)) (F : X.Modules)
    (t : ∀ i, Γ(F, U i))
    (ht : ∀ i j, modRes F (W := U i ⊓ U j) inf_le_left (t i) =
      ringRes (W := U i ⊓ U j) inf_le_left (r i j) • modRes F inf_le_right (t j))
    (W : X.Opens) (a : ∀ i, Γ(X, W ⊓ U i))
    (ha : ∀ i j, ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_right (a j) =
      ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left (a i) *
        ringRes (inf_le_left.trans inf_le_right) (r i j)) :
    ∃! s : Γ(F, W), ∀ i, modRes F (W := W ⊓ U i) inf_le_left s =
      a i • modRes F inf_le_right (t i) := by
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨F.presheaf, F.isSheaf⟩
  let V (i : I) := W ⊓ U i
  have cov : W ≤ ⨆ i, V i := by
    have h : ⨆ i, V i = W := by
      dsimp only [V]
      rw [← inf_iSup_eq, hU, inf_top_eq]
    rw [h]
  let s (i : I) : Γ(F, V i) := a i • modRes F inf_le_right (t i)
  apply G.existsUnique_gluing' V W (fun i => homOfLE inf_le_left) cov s
  intro i j
  change modRes F (W := V i ⊓ V j) inf_le_left (s i) = modRes F inf_le_right (s j)
  let wi : V i ⊓ V j ≤ U i := inf_le_left.trans inf_le_right
  let wj : V i ⊓ V j ≤ U j := inf_le_right.trans inf_le_right
  have e : modRes F wi (t i) = ringRes wi (r i j) • modRes F wj (t j) := by
    have h := congrArg (modRes F (le_inf wi wj)) (ht i j)
    simpa only [modRes_smul, modRes_trans, ringRes_trans] using h
  dsimp only [s]
  simp only [modRes_smul, modRes_trans]
  rw [ha i j, mul_smul, ← e]



section

variable {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)

private def Coefficients (W : X.Opens) := ∀ i, Γ(X, W ⊓ U i)

private instance (W : X.Opens) : AddCommGroup (Coefficients U W) := by
  unfold Coefficients
  infer_instance

private instance (W : X.Opens) : Module Γ(X, W) (Coefficients U W) := by
  letI (i : I) : Module Γ(X, W) Γ(X, W ⊓ U i) :=
    Module.compHom _ (ringRes (V := W) (W := W ⊓ U i) inf_le_left).hom
  exact Pi.module _ _ _

set_option maxHeartbeats 1000000 in
private def compatibleCoefficients (r : ∀ i (_j : I), Γ(X, U i)) (W : X.Opens) :
    Submodule Γ(X, W) (Coefficients U W) where
  carrier := { a | ∀ i j, ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_right (a j) =
      ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left (a i) *
        ringRes (inf_le_left.trans inf_le_right) (r i j) }
  zero_mem' := by
    intro i j
    change ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_right 0 =
      ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left 0 *
        ringRes (inf_le_left.trans inf_le_right) (r i j)
    rw [map_zero, map_zero, zero_mul]
  add_mem' := by
    intro a b ha hb i j
    change ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_right (a j + b j) =
      ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left (a i + b i) *
        ringRes (inf_le_left.trans inf_le_right) (r i j)
    rw [map_add, map_add, ha i j, hb i j, add_mul]
  smul_mem' := by
    intro c a ha i j
    change ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_right
        (ringRes (W := W ⊓ U j) inf_le_left c * a j) =
      ringRes (W := (W ⊓ U i) ⊓ (W ⊓ U j)) inf_le_left
        (ringRes (W := W ⊓ U i) inf_le_left c * a i) *
          ringRes (inf_le_left.trans inf_le_right) (r i j)
    rw [map_mul, map_mul, ringRes_trans, ringRes_trans, ha i j, mul_assoc]

private def restrictCoefficients (r : ∀ i (_j : I), Γ(X, U i)) {V W : X.Opens}
    (h : V ≤ W) (a : compatibleCoefficients U r W) : compatibleCoefficients U r V := by
  let v (i : I) : V ⊓ U i ≤ W ⊓ U i := inf_le_inf_right (U i) h
  refine ⟨fun i => ringRes (v i) (a.1 i), ?_⟩
  intro i j
  let b : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ (W ⊓ U i) ⊓ (W ⊓ U j) := inf_le_inf (v i) (v j)
  have ha := a.2 i j
  have he := congrArg (fun z : Γ(X, (W ⊓ U i) ⊓ (W ⊓ U j)) => ringRes b z) ha
  simpa only [map_mul, ringRes_trans] using he

set_option maxHeartbeats 1000000 in
private def twistPresheaf (r : ∀ i (_j : I), Γ(X, U i)) : X.PresheafOfModules where
  obj W := ModuleCat.of Γ(X, W.unop) (compatibleCoefficients U r W.unop)
  map {V W} f := ModuleCat.ofHom
    (X := ModuleCat.of Γ(X, V.unop) (compatibleCoefficients U r V.unop))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
      (ModuleCat.of Γ(X, W.unop) (compatibleCoefficients U r W.unop))) {
    toFun := restrictCoefficients U r f.unop.le
    map_add' := by
      intro a b
      apply Subtype.ext
      funext i
      exact map_add (ringRes (inf_le_inf_right (U i) f.unop.le)).hom (a.1 i) (b.1 i)
    map_smul' := by
      intro c a
      apply Subtype.ext
      funext i
      change ringRes (inf_le_inf_right (U i) f.unop.le)
          (ringRes (W := _ ⊓ U i) inf_le_left c * a.1 i) =
        ringRes (W := _ ⊓ U i) inf_le_left (ringRes f.unop.le c) *
          ringRes (inf_le_inf_right (U i) f.unop.le) (a.1 i)
      simp only [map_mul, ringRes_trans] }
  map_id W := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext i
    change X.presheaf.map (𝟙 (op (W.unop ⊓ U i))) (a.1 i) = a.1 i
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext i
    exact (ringRes_trans _ _ (a.1 i)).symm


private theorem ringRes_self {X : Scheme.{u}} (W : X.Opens) (a : Γ(X, W)) :
    ringRes (le_refl W) a = a := by
  change X.presheaf.map (𝟙 (op W)) a = a
  simp

private theorem coeff_compat {W Z : X.Opens}
    (r : ∀ i (_j : I), Γ(X, U i)) (a : compatibleCoefficients U r W) (i j : I)
    (hi : Z ≤ W ⊓ U i) (hj : Z ≤ W ⊓ U j) :
    ringRes hj (a.1 j) = ringRes hi (a.1 i) * ringRes (hi.trans inf_le_right) (r i j) := by
  have ha := congrArg (fun w : Γ(X, (W ⊓ U i) ⊓ (W ⊓ U j)) =>
    ringRes (le_inf hi hj) w) (a.2 i j)
  simpa only [map_mul, ringRes_trans] using ha

set_option maxHeartbeats 1400000 in
private theorem twistIsSheaf (r : ∀ i (_j : I), Γ(X, U i)) :
    TopCat.Presheaf.IsSheaf (X := X) (twistPresheaf U r).presheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro J V a ha
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let W := ⨆ j, V j
  let hV (j : J) : V j ≤ W := le_iSup V j
  let b (j : J) : compatibleCoefficients U r (V j) := a j
  have hb (j k : J) (i : I) :
      ringRes (inf_le_inf_right (U i) (inf_le_left : V j ⊓ V k ≤ V j)) ((b j).1 i) =
      ringRes (inf_le_inf_right (U i) (inf_le_right : V j ⊓ V k ≤ V k)) ((b k).1 i) :=
    congrArg (fun z : compatibleCoefficients U r (V j ⊓ V k) => z.1 i) (ha j k)
  have existsCoeff (i : I) : ∃ c : Γ(X, W ⊓ U i),
      ∀ j, ringRes (inf_le_inf_right (U i) (hV j)) c = (b j).1 i := by
    apply ExistsUnique.exists
    apply G.existsUnique_gluing' (fun j => V j ⊓ U i) (W ⊓ U i)
      (fun j => homOfLE (inf_le_inf_right (U i) (hV j))) (by rw [iSup_inf_eq]) (fun j => (b j).1 i)
    intro j k
    let T := (V j ⊓ U i) ⊓ (V k ⊓ U i)
    have hT : T ≤ (V j ⊓ V k) ⊓ U i := by
      dsimp only [T]
      exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    have H := congrArg (fun w : Γ(X, (V j ⊓ V k) ⊓ U i) => ringRes hT w) (hb j k i)
    change ringRes (W := T) inf_le_left ((b j).1 i) =
      ringRes (W := T) inf_le_right ((b k).1 i)
    simpa only [ringRes_trans] using H
  choose c hc using existsCoeff
  have hloc (Q : X.Opens) (hQ : Q ≤ W) :
      Q ≤ ⨆ j, Q ⊓ V j := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl hQ
  have hlocal (Q : X.Opens) (hQ : Q ≤ W) (x y : Γ(X, Q))
      (h : ∀ j, ringRes (W := Q ⊓ V j) inf_le_left x = ringRes inf_le_left y) : x = y :=
    G.eq_of_locally_eq' (fun j => Q ⊓ V j) Q (fun _ => homOfLE inf_le_left) (hloc Q hQ) x y h
  have hc' (j : J) (i : I) {T : X.Opens} (h : T ≤ V j ⊓ U i) :
      ringRes (h.trans (inf_le_inf_right (U i) (hV j))) (c i) = ringRes h ((b j).1 i) :=
    (ringRes_trans _ _ _).symm.trans (congrArg (ringRes h) (hc i j))
  let z : compatibleCoefficients U r W := ⟨c, by
    intro i k
    let Q := (W ⊓ U i) ⊓ (W ⊓ U k)
    change ringRes (W := Q) inf_le_right (c k) =
      ringRes (W := Q) inf_le_left (c i) * ringRes (inf_le_left.trans inf_le_right) (r i k)
    apply hlocal Q (inf_le_left.trans inf_le_left)
    intro j
    let T := Q ⊓ V j
    have hi : T ≤ V j ⊓ U i := le_inf inf_le_right
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have hk : T ≤ V j ⊓ U k := le_inf inf_le_right
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
    change ringRes (W := T) inf_le_left (ringRes (W := Q) inf_le_right (c k)) =
      ringRes inf_le_left (ringRes (W := Q) inf_le_left (c i) *
        ringRes (inf_le_left.trans inf_le_right) (r i k))
    rw [map_mul, ringRes_trans, ringRes_trans, ringRes_trans, hc' j i hi, hc' j k hk]
    exact coeff_compat U r (b j) i k hi hk⟩
  refine ⟨z, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext i
    exact hc i j
  · intro w hw
    change compatibleCoefficients U r W at w
    apply Subtype.ext
    funext i
    apply hlocal (W ⊓ U i) inf_le_left
    intro j
    have h := congrArg (fun v : compatibleCoefficients U r (V j) => v.1 i) (hw j)
    change ringRes (inf_le_inf_right (U i) (hV j)) (w.1 i) = (b j).1 i at h
    have hj : (W ⊓ U i) ⊓ V j ≤ V j ⊓ U i :=
      le_inf inf_le_right (inf_le_left.trans inf_le_right)
    have h' := congrArg (ringRes hj) (h.trans (hc i j).symm)
    simpa only [ringRes_trans] using h'

private def twist (r : ∀ i (_j : I), Γ(X, U i)) : X.Modules :=
  ⟨twistPresheaf U r, twistIsSheaf U r⟩

variable (r : ∀ i (_j : I), Γ(X, U i))
variable (hr : ∀ i, r i i = 1)
variable (hc : ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
  ringRes hi (r i j) * ringRes hj (r j k) = ringRes hi (r i k))

set_option maxHeartbeats 1000000 in
private def localCoeff (k : I) {W : X.Opens} (hW : W ≤ U k) (a : Γ(X, W)) :
    compatibleCoefficients U r W := ⟨fun i =>
      ringRes (W := W ⊓ U i) inf_le_left a *
        ringRes (inf_le_left.trans hW) (r k i), by
  intro i j
  simp only [map_mul, ringRes_trans, mul_assoc, hc]⟩

set_option maxHeartbeats 1000000 in
include hc in
private def twistOverHom (k : I) :
    SheafOfModules.unit (X.ringCatSheaf.over (U k)) ⟶ (twist U r).over (U k) where
  val := {
    app := fun W => by
      change ModuleCat.of Γ(X, W.unop.left) Γ(X, W.unop.left) ⟶
        ModuleCat.of Γ(X, W.unop.left) (compatibleCoefficients U r W.unop.left)
      exact ModuleCat.ofHom
        (X := Γ(X, W.unop.left))
        (Y := compatibleCoefficients U r W.unop.left) {
      toFun := localCoeff U r hc k W.unop.hom.le
      map_add' := by
        intro a b
        apply Subtype.ext
        funext i
        dsimp only [localCoeff]
        rw [map_add, add_mul]
        rfl
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext i
        change ringRes inf_le_left (c * a) * ringRes _ (r k i) =
          ringRes inf_le_left c * (ringRes inf_le_left a * ringRes _ (r k i))
        rw [map_mul, mul_assoc] }
    naturality := by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      funext i
      symm
      let a' : Γ(X, V.unop.left) := a
      have h : W.unop.left ≤ V.unop.left := f.unop.left.le
      change ringRes (inf_le_inf_right (U i) h)
        (ringRes (W := V.unop.left ⊓ U i) inf_le_left a' *
          ringRes (inf_le_left.trans V.unop.hom.le) (r k i)) =
        ringRes (W := W.unop.left ⊓ U i) inf_le_left (ringRes h a') *
          ringRes (inf_le_left.trans W.unop.hom.le) (r k i)
      simp only [map_mul, ringRes_trans] }

set_option maxHeartbeats 1000000 in
include hr in
private theorem localCoeff_bijective (k : I) (W : X.Opens) (hW : W ≤ U k) :
    Function.Bijective (localCoeff U r hc k hW) := by
  let hk : W ≤ W ⊓ U k := le_inf le_rfl hW
  have hl (a : Γ(X, W)) : ringRes hk ((localCoeff U r hc k hW a).1 k) = a := by
    change ringRes hk (ringRes inf_le_left a * ringRes _ (r k k)) = a
    rw [hr, map_one, mul_one, ringRes_trans, ringRes_self]
  constructor
  · intro a b h
    exact (hl a).symm.trans ((congrArg (fun v : compatibleCoefficients U r W =>
      ringRes hk (v.1 k)) h).trans (hl b))
  · intro a
    refine ⟨ringRes hk (a.1 k), ?_⟩
    apply Subtype.ext
    funext i
    change ringRes (W := W ⊓ U i) inf_le_left (ringRes hk (a.1 k)) *
      ringRes (inf_le_left.trans hW) (r k i) = a.1 i
    rw [ringRes_trans]
    simpa only [ringRes_self] using
      (coeff_compat U r a k i (inf_le_left.trans hk) le_rfl).symm

set_option maxHeartbeats 1000000 in
include hr hc in
private def twistOverIso (k : I) :
    SheafOfModules.unit (X.ringCatSheaf.over (U k)) ≅ (twist U r).over (U k) := by
  let h := twistOverHom U r hc k
  have hW (W : (Over (U k))ᵒᵖ) : IsIso (h.val.app W) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact localCoeff_bijective U r hr hc k W.unop.left W.unop.hom.le
  exact (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => @asIso _ _ _ _ (h.val.app W) (hW W))
      (fun {_ _} f => h.val.naturality f))


end

section

variable {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)
variable (hU : ⨆ i, U i = ⊤) (r : ∀ i (_j : I), Γ(X, U i)) (F : X.Modules)
variable (t : ∀ i, Γ(F, U i))
variable (ht : ∀ i j, modRes F (W := U i ⊓ U j) inf_le_left (t i) =
  ringRes (W := U i ⊓ U j) inf_le_left (r i j) • modRes F inf_le_right (t j))

private def gluedProduct (W : X.Opens) (a : compatibleCoefficients U r W) : Γ(F, W) :=
  (glueProducts U hU r F t ht W a.1 a.2).exists.choose

private theorem gluedProduct_res (W : X.Opens) (a : compatibleCoefficients U r W) (i : I) :
    modRes F (W := W ⊓ U i) inf_le_left (gluedProduct U hU r F t ht W a) =
      a.1 i • modRes F inf_le_right (t i) :=
  (glueProducts U hU r F t ht W a.1 a.2).exists.choose_spec i

include hU in
private theorem modRes_ext (W : X.Opens) (s s' : Γ(F, W))
    (h : ∀ i, modRes F (W := W ⊓ U i) inf_le_left s = modRes F inf_le_left s') :
    s = s' := by
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨F.presheaf, F.isSheaf⟩
  exact G.eq_of_locally_eq' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hU, inf_top_eq]) s s' h

private theorem modRes_add {X : Scheme.{u}} (F : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (s t : Γ(F, V)) : modRes F h (s + t) = modRes F h s + modRes F h t :=
  map_add (F.presheaf.map (homOfLE h).op).hom s t

set_option maxHeartbeats 1200000 in
private def twistMap : twist U r ⟶ F where
  val := {
    app W := ModuleCat.ofHom (X := compatibleCoefficients U r W.unop)
      (Y := Γ(F, W.unop)) {
      toFun := gluedProduct U hU r F t ht W.unop
      map_add' := by
        intro a b
        apply modRes_ext U hU F
        intro i
        rw [gluedProduct_res, modRes_add, gluedProduct_res, gluedProduct_res]
        exact add_smul (a.1 i) (b.1 i) _
      map_smul' := by
        intro c a
        apply modRes_ext U hU F
        intro i
        rw [gluedProduct_res, modRes_smul, gluedProduct_res]
        change (ringRes (W := W.unop ⊓ U i) inf_le_left c * a.1 i) •
          modRes F inf_le_right (t i) =
          ringRes inf_le_left c • (a.1 i • modRes F inf_le_right (t i))
        exact mul_smul (ringRes (W := W.unop ⊓ U i) inf_le_left c) (a.1 i)
          (modRes F (W := W.unop ⊓ U i) inf_le_right (t i)) }
    naturality := by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change gluedProduct U hU r F t ht W.unop (restrictCoefficients U r f.unop.le a) =
        modRes F f.unop.le (gluedProduct U hU r F t ht V.unop a)
      apply modRes_ext U hU F
      intro i
      rw [gluedProduct_res]
      let h : W.unop ⊓ U i ≤ V.unop ⊓ U i := inf_le_inf_right _ f.unop.le
      have H := congrArg (modRes F h) (gluedProduct_res U hU r F t ht V.unop a i)
      simpa only [modRes_trans, modRes_smul, restrictCoefficients] using H.symm }

variable (hr : ∀ i, r i i = 1)
variable (hc : ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
  ringRes hi (r i j) * ringRes hj (r j k) = ringRes hi (r i k))

include hr in
private theorem gluedProduct_local (k : I) {W : X.Opens} (hW : W ≤ U k) (a : Γ(X, W)) :
    gluedProduct U hU r F t ht W (localCoeff U r hc k hW a) =
      a • modRes F hW (t k) := by
  let h : W ≤ W ⊓ U k := le_inf le_rfl hW
  have H := congrArg (modRes F h)
    (gluedProduct_res U hU r F t ht W (localCoeff U r hc k hW a) k)
  change modRes F h (modRes F inf_le_left _) =
    modRes F h ((ringRes inf_le_left a * ringRes _ (r k k)) • modRes F inf_le_right (t k)) at H
  simpa only [hr, map_one, mul_one, modRes_smul, modRes_trans, ringRes_trans,
    ringRes_self, modRes_self] using H

set_option maxHeartbeats 1400000 in
private theorem twistMap_hits (k : I) (g : (F.over (U k)).GeneratingSections) (b : g.I)
    (hb : t k = (g.s b).1 (op (Over.mk (𝟙 (U k))))) :
    SheafOfModules.ιFree b ≫ g.π =
      (twistOverIso U r hr hc k).hom ≫
        (SheafOfModules.overFunctor X.ringCatSheaf (U k)).map (twistMap U hU r F t ht) := by
  let M := F.over (U k)
  apply M.unitHomEquiv.injective
  have eq : SheafOfModules.ιFree b ≫ g.π = M.unitHomEquiv.symm (g.s b) := by
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    exact congrArg (fun s => M.unitHomEquiv.symm (s b)) (M.freeHomEquiv.apply_symm_apply g.s)
  rw [eq, Equiv.apply_symm_apply]
  change g.s b = _
  apply Subtype.ext
  funext W
  rw [SheafOfModules.unitHomEquiv_apply_coe]
  change (g.s b).1 W =
    gluedProduct U hU r F t ht W.unop.left (localCoeff U r hc k W.unop.hom.le 1)
  rw [gluedProduct_local U hU r F t ht hr hc, one_smul, hb]
  let f : W.unop ⟶ Over.mk (𝟙 (U k)) := Over.homMk W.unop.hom (Category.comp_id _)
  exact (PresheafOfModules.sections_property (g.s b) f.op).symm

end


section
open SheafOfModules

set_option maxHeartbeats 1000000 in

private theorem epiOfCover {X : Scheme.{u}} {J : Type u} (U : J → X.Opens)
    (hU : (Opens.grothendieckTopology X).CoversTop U)
    {M N : SheafOfModules.{u} X.ringCatSheaf} (p : M ⟶ N)
    (hp : ∀ j, Epi ((overFunctor X.ringCatSheaf (U j)).map p)) : Epi p := by
  constructor
  intro L f g h
  have hfg (j : J) :
      (overFunctor X.ringCatSheaf (U j)).map f = (overFunctor X.ringCatSheaf (U j)).map g := by
    let T := overFunctor X.ringCatSheaf (U j)
    letI : Epi (T.map p) := hp j
    apply (cancel_epi (T.map p)).1
    change T.map p ≫ T.map f = T.map p ≫ T.map g
    exact (T.map_comp p f).symm.trans ((congrArg T.map h).trans (T.map_comp p g))
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply (forget₂ _ AddCommGrpCat).map_injective
  let S := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  change (S.map f.val).app V = (S.map g.val).app V
  apply L.isSheaf.hom_ext (hU.cover V.unop)
  rintro ⟨W, a, j, ⟨b⟩⟩
  change (S.map f.val).app (.op V.unop) ≫ (S.obj L.val).map a.op =
    (S.map g.val).app (.op V.unop) ≫ (S.obj L.val).map a.op
  rw [← (S.map f.val).naturality a.op, ← (S.map g.val).naturality a.op]
  congr 1
  let T := overFunctor X.ringCatSheaf (U j)
  have hw := congrArg (fun (r : T.obj N ⟶ T.obj L) => r.val.app (.op (Over.mk b))) (hfg j)
  exact congrArg ((forget₂ _ AddCommGrpCat).map) hw

private theorem overPreservesCoproduct {X : Scheme.{u}} (U : X.Opens)
    {I : Type u} (A : I → SheafOfModules.{u} X.ringCatSheaf) :
    PreservesColimit (Discrete.functor A) (overFunctor X.ringCatSheaf U) := by
  let T := overFunctor X.ringCatSheaf U
  let E := Scheme.Modules.overEquiv U
  let B : I → X.Modules := A
  have hB : PreservesColimit (Discrete.functor B) (Scheme.Modules.restrictFunctor U.ι) :=
    inferInstance
  haveI : PreservesColimit (Discrete.functor A) (Scheme.Modules.restrictFunctor U.ι) :=
    hB
  letI h : PreservesColimit (Discrete.functor A) (T ⋙ E.functor) :=
    preservesColimit_of_natIso _ (Scheme.Modules.overFunctorEquiv U).symm
  exact preservesColimit_of_reflects_of_preserves (K := Discrete.functor A) T E.functor

private theorem isIsoOfFreeIso {X : Scheme.{u}} (U : X.Opens) {L : SheafOfModules.{u} X.ringCatSheaf}
    {I : Type u} (e : free (R := X.ringCatSheaf.over U) I ≅ L.over U) :
    IsIso (((free.generatingSections (R := X.ringCatSheaf.over U) I).ofEpi e.hom).π) := by
  have h : ((free.generatingSections (R := X.ringCatSheaf.over U) I).ofEpi e.hom).π = e.hom := by
    rw [GeneratingSections.ofEpi_π, free.generatingSections_π]
    exact Category.id_comp e.hom
  rw [h]
  exact e.isIso_hom

set_option maxHeartbeats 800000 in
private theorem coproductCover {X : Scheme.{u}} {I J : Type u} (U : J → X.Opens)
    (hU : (Opens.grothendieckTopology X).CoversTop U)
    {F : SheafOfModules.{u} X.ringCatSheaf} (A : I → SheafOfModules.{u} X.ringCatSheaf) (f : ∀ i, A i ⟶ F)
    (e : ∀ j i, unit (X.ringCatSheaf.over (U j)) ≅ (A i).over (U j))
    (gen : ∀ j, (F.over (U j)).GeneratingSections)
    (hit : ∀ j (a : (gen j).I), ∃ i, ιFree a ≫ (gen j).π =
      (e j i).hom ≫ (overFunctor X.ringCatSheaf (U j)).map (f i)) :
    ∃ (L : SheafOfModules.{u} X.ringCatSheaf) (_ : L.IsLocallyFree) (p : L ⟶ F), Epi p := by
  let L : SheafOfModules.{u} X.ringCatSheaf := ∐ A
  let p : L ⟶ F := Sigma.desc f
  let T (j : J) := overFunctor X.ringCatSheaf (U j)
  letI (j : J) : PreservesColimit (Discrete.functor A) (T j) := overPreservesCoproduct (U j) A
  let tr (j : J) : free (R := X.ringCatSheaf.over (U j)) I ≅ L.over (U j) :=
    haveI : PreservesColimit (Discrete.functor A) (T j) := overPreservesCoproduct (U j) A
    Sigma.mapIso (e j) ≪≫ (PreservesCoproduct.iso (T j) A).symm
  have lf : L.IsLocallyFree := by
    let σ (j : J) : (L.over (U j)).GeneratingSections :=
      (free.generatingSections (R := X.ringCatSheaf.over (U j)) I).ofEpi (tr j).hom
    let q : L.LocalGeneratorsData := {
      I := J
      X := U
      coversTop := hU
      generators := σ }
    have hσ (j : J) : IsIso (σ j).π := isIsoOfFreeIso (U j) (L := L) (I := I) (tr j)
    letI : q.IsLocallyFreeData := by
      constructor
      intro j
      change IsIso (σ j).π
      exact hσ j
    exact q.isLocallyFree
  refine ⟨L, lf, p, epiOfCover U hU p ?_⟩
  intro j
  classical
  let b (a : (gen j).I) := (hit j a).choose
  let q : free (gen j).I ⟶ L.over (U j) :=
    Sigma.desc (fun a => (e j (b a)).hom ≫ (T j).map (Sigma.ι A (b a)))
  have hp : q ≫ (T j).map p = (gen j).π := by
    apply (isColimitFreeCofan (gen j).I).hom_ext
    rintro ⟨a⟩
    change ιFree a ≫ q ≫ (T j).map p = ιFree a ≫ (gen j).π
    have h : ιFree a ≫ (gen j).π = (e j (b a)).hom ≫ (T j).map (f (b a)) :=
      (hit j a).choose_spec
    rw [h]
    have hq : ιFree a ≫ q = (e j (b a)).hom ≫ (T j).map (Sigma.ι A (b a)) :=
      Sigma.ι_desc _ a
    rw [← Category.assoc, hq, Category.assoc, ← (T j).map_comp, Sigma.ι_desc]
  exact epi_of_epi_fac hp


end

set_option maxHeartbeats 1000000 in
private theorem affineClearing {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) (eq : X.basicOpen r = V) (h : V ≤ U) :
    (∀ s : Γ(F, V), ∃ (n : ℕ) (t : Γ(F, U)),
      modRes F h t = ringRes h r ^ n • s) ∧
    (∀ t : Γ(F, U), modRes F h t = 0 → ∃ n : ℕ, r ^ n • t = 0) := by
  subst V
  exact affineBasicClearing F hU r

set_option maxHeartbeats 1600000 in
private theorem existsLocallyFreeCover (X : Scheme.{u}) [IsNoetherian X]
    (hX : IsQuasiProjective X) (F : X.Modules) (hF : F.IsQuasicoherent) :
    ∃ (L : X.Modules) (_ : L.IsLocallyFree) (p : L ⟶ F), Epi p := by
  classical
  letI : F.IsQuasicoherent := hF
  obtain ⟨R, n, ι, hι⟩ := hX
  letI : IsImmersion ι := hι
  obtain ⟨J, hJ, d, hd, g, hg, cov, hg'⟩ := refinedCharts ι
  letI : Finite J := hJ
  let U := pulledChart g ι
  let r := pulledRatio g hg ι
  have hU (i : J) : IsAffineOpen (U i) := affinePulledChart g hg hd ι i (hg' i)
  have overlap (i j : J) : X.basicOpen (r i j) = U i ⊓ U j := pulledChart_inf g hg hd ι i j
  have diagonal (i : J) : r i i = 1 := pulledRatio_refl g hg ι i
  have trans (i j k : J) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
      ringRes hi (r i j) * ringRes hj (r j k) = ringRes hi (r i k) :=
    pulledRatio_cocycle g hg ι i j k hi hj
  have lift (k : J) (s : Γ(F, U k)) (i : J) : ∃ (p : ℕ) (t : Γ(F, U i)),
      modRes F inf_le_left t =
        ringRes (W := U i ⊓ U k) inf_le_left (r i k) ^ p • modRes F inf_le_right s :=
    (affineClearing F (hU i) (r i k) (overlap i k) inf_le_left).1 (modRes F inf_le_right s)
  have kill (k i j : J) (z : Γ(F, U i ⊓ U j))
      (hz : modRes F (W := U i ⊓ U j ⊓ U k) inf_le_left z = 0) :
      ∃ p : ℕ, ringRes (W := U i ⊓ U j) inf_le_left (r i k) ^ p • z = 0 := by
    have hV : IsAffineOpen (U i ⊓ U j) := overlap i j ▸ (hU i).basicOpen (r i j)
    let b := ringRes (W := U i ⊓ U j) inf_le_left (r i k)
    have hb : X.basicOpen b = U i ⊓ U j ⊓ U k := by
      change X.basicOpen (X.presheaf.map (homOfLE inf_le_left).op (r i k)) = _
      rw [Scheme.basicOpen_res, overlap, ← inf_assoc, inf_eq_left.mpr inf_le_left]
    exact (affineClearing F hV b hb inf_le_left).2 z hz
  let gen (k : J) := affineGenerators F (hU k)
  let I := Σ k, (gen k).I
  let s (a : I) : Γ(F, U a.1) := ((gen a.1).s a.2).1 (op (Over.mk (𝟙 (U a.1))))
  choose p t ht hcon using fun a : I =>
    extendTwistedSection U r diagonal trans F a.1 (s a) (lift a.1 (s a)) (kill a.1)
  let ρ (a : I) (i j : J) := r i j ^ p a
  have hrefl (a : I) (i : J) : ρ a i i = 1 := by simp [ρ, diagonal]
  have htrans (a : I) (i j k : J) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
      ringRes hi (ρ a i j) * ringRes hj (ρ a j k) = ringRes hi (ρ a i k) := by
    simp only [ρ, map_pow, ← mul_pow, trans i j k W hi hj]
  have ht' (a : I) (i j : J) :
      modRes F (W := U i ⊓ U j) inf_le_left (t a i) =
        ringRes (W := U i ⊓ U j) inf_le_left (ρ a i j) • modRes F inf_le_right (t a j) := by
    simpa only [ρ, map_pow] using hcon a i j
  exact coproductCover U ((Opens.coversTop_iff (↥X) U).mpr cov)
    (fun a : I => twist U (ρ a))
    (fun a => twistMap U cov (ρ a) F (t a) (ht' a))
    (fun k a => twistOverIso U (ρ a) (hrefl a) (htrans a) k) gen
    (fun k b => ⟨⟨k, b⟩, twistMap_hits U cov (ρ ⟨k, b⟩) F (t ⟨k, b⟩) (ht' ⟨k, b⟩)
      (hrefl ⟨k, b⟩) (htrans ⟨k, b⟩) k (gen k) b (ht ⟨k, b⟩)⟩)


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 50000 in
private theorem awayKernel {R : Type u} [CommRing R] (r : R)
    {K M N K' M' N' : ModuleCat.{u} R}
    (k : K ⟶ K') (m : M ⟶ M') (n : N ⟶ N')
    (i : K ⟶ M) (i' : K' ⟶ M') (f : M ⟶ N) (f' : M' ⟶ N')
    (hi : i ≫ m = k ≫ i') (hf : f ≫ n = m ≫ f')
    (hiinj : Function.Injective i.hom) (hi'inj : Function.Injective i'.hom)
    (he : Function.Exact i.hom f.hom) (he' : Function.Exact i'.hom f'.hom)
    (hm : IsLocalizedModule.Away r m.hom) (hn : IsLocalizedModule.Away r n.hom)
    (hu : IsUnit (algebraMap R (Module.End R K') r)) :
    IsLocalizedModule.Away r k.hom := by
  have hiapp (x : K) : m (i x) = i' (k x) := congrArg (fun g : K ⟶ M' => g x) hi
  have hfapp (x : M) : n (f x) = f' (m x) := congrArg (fun g : M ⟶ N' => g x) hf
  refine IsLocalizedModule.Away.mk_of_addCommGroup hu ?_ ?_
  · intro x
    obtain ⟨a, y, hy⟩ := IsLocalizedModule.Away.surj m.hom r (i' x)
    have hy' : n.hom (f.hom y) = n.hom 0 := by
      have hassoc := hfapp y
      change n.hom (f.hom y) = f'.hom (m.hom y) at hassoc
      rw [hassoc, ← hy, f'.hom.map_smul, he'.apply_apply_eq_zero, smul_zero, map_zero]
    obtain ⟨b, hb⟩ := IsLocalizedModule.Away.exists_of_eq r hy'
    have hby : f.hom (r ^ b • y) = 0 := by rw [f.hom.map_smul, hb, smul_zero]
    obtain ⟨z, hz⟩ := (he _).mp hby
    refine ⟨b + a, z, hi'inj ?_⟩
    change i'.hom (r ^ (b + a) • x) = i'.hom (k.hom z)
    have hcomm := hiapp z
    change m.hom (i.hom z) = i'.hom (k.hom z) at hcomm
    rw [← hcomm, hz, m.hom.map_smul, pow_add, mul_smul, i'.hom.map_smul, i'.hom.map_smul, hy]
  · intro x hx
    have hx' : m.hom (i.hom x) = m.hom 0 := by
      have hcomm := hiapp x
      change m.hom (i.hom x) = i'.hom (k.hom x) at hcomm
      rw [hcomm, hx, map_zero, map_zero]
    obtain ⟨a, ha⟩ := IsLocalizedModule.Away.exists_of_eq r hx'
    refine ⟨a, hiinj ?_⟩
    rw [i.hom.map_smul, map_zero, ha, smul_zero]

private noncomputable def specEval (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (Spec R).Modules ⥤ ModuleCat.{u} R :=
  SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U) ⋙
    ModuleCat.restrictScalars
      (((Spec R).ringCatSheaf.obj.map ((initialOpOfTerminal isTerminalTop).to (.op U))).hom) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom

private noncomputable instance specEvalLimits (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    PreservesLimitsOfShape WalkingParallelPair (specEval R U) := by
  let A := (Spec R).ringCatSheaf
  let a := ((Spec R).presheaf.map U.leTop.op).hom
  let b := (Scheme.ΓSpecIso R).inv.hom
  let E : (Spec R).Modules ⥤ ModuleCat.{u} Γ(Spec R, U) := SheafOfModules.evaluation A (.op U)
  let T := ModuleCat.restrictScalars.{u} a
  let S := ModuleCat.restrictScalars.{u} b
  letI : PreservesLimitsOfShape WalkingParallelPair E := by
    change PreservesLimitsOfShape WalkingParallelPair (SheafOfModules.evaluation.{u} A (.op U))
    infer_instance
  letI : T.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj a).isRightAdjoint
  letI : S.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj b).isRightAdjoint
  change PreservesLimitsOfShape WalkingParallelPair (E ⋙ T ⋙ S)
  infer_instance

private noncomputable instance specEvalAdditive (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (specEval R U).Additive where
  map_add := by intros; rfl

private theorem evalKernelExact {R : CommRingCat.{u}} (U : (Spec R).Opens)
    {M N : (Spec R).Modules} (f : M ⟶ N) :
    Function.Exact ((specEval R U).map (kernel.ι f)).hom ((specEval R U).map f).hom := by
  let G := specEval R U
  have hz : G.map (kernel.ι f) ≫ G.map f = 0 := by
    rw [← G.map_comp, kernel.condition, G.map_zero]
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (ShortComplex.mk _ _ hz)).1
  exact ShortComplex.exact_of_f_is_kernel _
    (isLimitOfHasKernelOfPreservesLimit (specEval R U) f)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 50000 in
private theorem affineKernel {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    (f : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel f).IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).2
  apply (isIso_fromTildeΓ_iff_isLocalizing _).2
  have hM := (isIso_fromTildeΓ_iff_isLocalizing M).1 ((isQuasicoherent_iff_isIso_fromTildeΓ M).1 inferInstance)
  have hN := (isIso_fromTildeΓ_iff_isLocalizing N).1 ((isQuasicoherent_iff_isIso_fromTildeΓ N).1 inferInstance)
  intro r
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let a := (homOfLE (show U ≤ ⊤ from le_top)).op
  let G := specEval R (⊤ : (Spec R).Opens)
  let H := specEval R U
  let ψ (A : (Spec R).Modules) : G.obj A ⟶ H.obj A := (modulesSpecToSheaf.obj A).obj.map a
  have comm {A B : (Spec R).Modules} (g : A ⟶ B) :
      G.map g ≫ ψ B = ψ A ≫ H.map g :=
    ((modulesSpecToSheaf.map g).hom.naturality a).symm
  change IsLocalizedModule.Away r (ψ (kernel f)).hom
  have (A : (Spec R).Modules) : IsUnit (algebraMap R (Module.End R (H.obj A)) r) :=
    Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := A) (U := U) r le_rfl
  exact awayKernel r (ψ _) (ψ M) (ψ N)
    (G.map (kernel.ι f)) (H.map (kernel.ι f)) (G.map f) (H.map f) (comm _) (comm _)
    ((ModuleCat.mono_iff_injective _).1 (Fork.IsLimit.mono
      (isLimitOfHasKernelOfPreservesLimit G f)))
    ((ModuleCat.mono_iff_injective _).1 (Fork.IsLimit.mono
      (isLimitOfHasKernelOfPreservesLimit H f)))
    (evalKernelExact _ f) (evalKernelExact _ f) (hM r) (hN r) (this _)

private theorem restrictPreservesKernel {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] {M N : Y.Modules} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (Scheme.Modules.restrictFunctor g) := by
  refine ⟨fun {c} hc => ⟨?_⟩⟩
  letI : (SheafOfModules.forget.{u} X.ringCatSheaf).Full :=
    (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).full
  letI : (SheafOfModules.forget.{u} X.ringCatSheaf).Faithful :=
    (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).faithful
  let T := SheafOfModules.forget.{u} X.ringCatSheaf
  let D : WalkingParallelPair ⥤ SheafOfModules.{u} X.ringCatSheaf :=
    parallelPair f 0 ⋙ Scheme.Modules.restrictFunctor g
  haveI hD : ReflectsLimit D T := inferInstance
  refine @isLimitOfReflects _ _ _ _ _ _ D T _ ?_ hD
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro U
  let E : Y.Modules ⥤ ModuleCat.{u} Γ(Y, g.opensFunctor.obj U.unop) :=
    SheafOfModules.evaluation Y.ringCatSheaf (.op (g.opensFunctor.obj U.unop))
  let T := ModuleCat.restrictScalars.{u} (g.appIso U.unop).inv.hom
  letI : PreservesLimitsOfShape WalkingParallelPair E := by
    change PreservesLimitsOfShape WalkingParallelPair
      (SheafOfModules.evaluation.{u} Y.ringCatSheaf (.op (g.opensFunctor.obj U.unop)))
    infer_instance
  letI : T.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj (g.appIso U.unop).inv.hom).isRightAdjoint
  exact isLimitOfPreserves (E ⋙ T) hc

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 50000 in
private theorem kernelIsQuasicoherent {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    (kernel f).IsQuasicoherent := by
  letI : M.IsQuasicoherent := hM
  letI : N.IsQuasicoherent := hN
  let U (i : X.affineOpens) : X.Opens := i.1
  have hU : IsOpenCover U := X.isBasis_affineOpens.isOpenCover
  have hcov : (Opens.grothendieckTopology X).CoversTop U := (Opens.coversTop_iff (↥X) U).mpr hU
  have hin (i : X.affineOpens) : ((kernel f).over (U i)).IsQuasicoherent := by
    let Y := (U i).toScheme
    haveI : IsAffine Y := i.2
    let g : Spec (Y.presheaf.obj (.op ⊤)) ⟶ X := Y.isoSpec.inv ≫ (U i).ι
    let G := Scheme.Modules.restrictFunctor g
    haveI : PreservesLimit (parallelPair f 0) G := restrictPreservesKernel g f
    haveI : G.Additive := { map_add := by intros; rfl }
    let move : G.obj (kernel f) ≅ kernel (G.map f) := PreservesKernel.iso G f
    haveI : (G.obj M).IsQuasicoherent := inferInstance
    haveI : (G.obj N).IsQuasicoherent := inferInstance
    letI hh := affineKernel (G.map f)
    let A := kernel (G.map f)
    letI hIso : IsIso A.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ A).1 hh
    let Q := (moduleSpecΓFunctor (R := Y.presheaf.obj (.op ⊤))).obj A
    let P : A.Presentation := by
      refine @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ A A.fromTildeΓ hIso ?_
      exact presentationTilde Q .univ (by simp) _ (Submodule.span_eq _)
    let T := Scheme.Modules.restrictFunctor Y.isoSpec.hom
    let e : G ⋙ T ≅ Scheme.Modules.restrictFunctor (U i).ι :=
      (Scheme.Modules.restrictFunctorComp Y.isoSpec.hom g).symm ≪≫
        Scheme.Modules.restrictFunctorCongr (by simp [g])
    let E := Scheme.Modules.overEquiv (U i)
    letI : PreservesColimitsOfSize.{u,u} T :=
      inferInstanceAs (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor Y.isoSpec.hom))
    letI : PreservesColimitsOfSize.{u,u} E.inverse := inferInstance
    letI hCol : PreservesColimitsOfSize.{u,u} (T ⋙ E.inverse) := inferInstance
    let η : (T ⋙ E.inverse).obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
      E.inverse.mapIso (Scheme.Modules.restrictUnitIso _) ≪≫
        (U i).sheafOfModulesEquivOverInverseUnit X.ringCatSheaf
    let e' : (T ⋙ E.inverse).obj A ≅ (kernel f).over (U i) :=
      (T ⋙ E.inverse).mapIso move.symm ≪≫ E.inverse.mapIso (e.app _) ≪≫
        E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv (U i)).app _).symm ≪≫
        (E.unitIso.app _).symm
    let p : ((T ⋙ E.inverse).obj A).Presentation :=
      @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P (T ⋙ E.inverse) hCol η.symm
    exact (SheafOfModules.Presentation.ofIsIso e'.hom p).isQuasicoherent
  exact @SheafOfModules.IsQuasicoherent.of_coversTop _ _ _ _ _ _ _ _ (kernel f) _ U hcov hin

private structure LocallyFreeCover {X : Scheme.{u}} (F : X.Modules) where
  obj : X.Modules
  locallyFree : obj.IsLocallyFree
  hom : obj ⟶ F
  epi : Epi hom

private noncomputable def chooseCover {X : Scheme.{u}} [IsNoetherian X]
    (hX : IsQuasiProjective X) (F : X.Modules) (hF : F.IsQuasicoherent) :
    LocallyFreeCover F :=
  let h := existsLocallyFreeCover X hX F hF
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

private structure CoverStep (X : Scheme.{u}) where
  target : X.Modules
  quasicoherent : target.IsQuasicoherent
  cover : LocallyFreeCover target

private noncomputable def coverSteps {X : Scheme.{u}} [IsNoetherian X]
    (hX : IsQuasiProjective X) (F : X.Modules) (hF : F.IsQuasicoherent) :
    ℕ → CoverStep X
  | 0 => ⟨F, hF, chooseCover hX F hF⟩
  | n + 1 =>
    let previous := coverSteps hX F hF n
    let K := kernel previous.cover.hom
    let hL : previous.cover.obj.IsQuasicoherent := by
      obtain ⟨q, hq⟩ := previous.cover.locallyFree.exists_isLocallyFreeData
      exact q.quasiCoherentData.isQuasicoherent
    let hK : K.IsQuasicoherent :=
      kernelIsQuasicoherent previous.cover.hom hL previous.quasicoherent
    ⟨K, hK, chooseCover hX K hK⟩

private theorem exactCoverKernel {X : Scheme.{u}} {A B C : X.Modules}
    (g : B ⟶ C) (p : A ⟶ kernel g) [Epi p] :
    (ShortComplex.mk (p ≫ kernel.ι g) g (by simp)).Exact := by
  apply (ShortComplex.exact_iff_epi_kernel_lift _).2
  have h : kernel.lift g (p ≫ kernel.ι g) (by simp) = p := by
    rw [← cancel_mono (kernel.ι g), kernel.lift_ι]
  change Epi (kernel.lift g (p ≫ kernel.ι g) _)
  rw [h]
  infer_instance

private theorem exactCoverKernelCompMono {X : Scheme.{u}} {A B C D : X.Modules}
    (g : B ⟶ C) (p : A ⟶ kernel g) [Epi p] (i : C ⟶ D) [Mono i] :
    (ShortComplex.mk (p ≫ kernel.ι g) (g ≫ i) (by simp [Category.assoc])).Exact := by
  let S := ShortComplex.mk (p ≫ kernel.ι g) g (by simp)
  let T := ShortComplex.mk (p ≫ kernel.ι g) (g ≫ i) (by simp [Category.assoc])
  let φ : S ⟶ T := ⟨𝟙 _, 𝟙 _, i, by simp [S, T], by simp [S, T]⟩
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (exactCoverKernel g p)

private theorem coverKernelZero {X : Scheme.{u}} {A B C : X.Modules}
    (g : B ⟶ C) (p : A ⟶ kernel g) : (p ≫ kernel.ι g) ≫ g = 0 := by
  simp

private theorem coverKernelCompZero {X : Scheme.{u}} {A B C D : X.Modules}
    (g : B ⟶ C) (p : A ⟶ kernel g) (i : C ⟶ D) :
    (p ≫ kernel.ι g) ≫ (g ≫ i) = 0 := by
  rw [← Category.assoc, coverKernelZero, zero_comp]

theorem OMA.solution : type_of% @OMA.S_mo_360971.main := by
  intro X _ hX F hF
  let s := coverSteps hX F hF
  let p (n : ℕ) := (s n).cover.hom
  have ep (n : ℕ) : Epi (p n) := (s n).cover.epi
  let d (n : ℕ) : (s (n + 1)).cover.obj ⟶ (s n).cover.obj :=
    p (n + 1) ≫ kernel.ι (p n)
  refine ⟨{
    L := fun n => (s n).cover.obj
    locallyFree := fun n => (s n).cover.locallyFree
    d := d
    augment := p 0
    epi_augment := ep 0
    d_augment := coverKernelZero (p 0) (p 1)
    exact_zero := @exactCoverKernel X _ _ _ (p 0) (p 1) (ep 1)
    d_squared := fun n => coverKernelCompZero (p (n + 1)) (p (n + 2)) (kernel.ι (p n))
    exact_succ := fun n =>
      @exactCoverKernelCompMono X _ _ _ _ (p (n + 1)) (p (n + 2)) (ep (n + 2))
        (kernel.ι (p n)) (show Mono (kernel.ι (p n)) from inferInstance)
  }⟩

