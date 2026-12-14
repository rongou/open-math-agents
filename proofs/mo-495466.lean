import OMAStatements.S_mo_495466

/- Crux.
For every K R : Type u, with instances of NontriviallyNormedField K,
IsUltrametricDist K, LocallyCompactSpace K, CommRing R, and Algebra K R,
for every g : ℕ with Algebra.IsStandardSmoothOfRelativeDimension g K R,
and for every e : R →ₐ[K] K and f : R, HasLocalExpansion g e f holds.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj OMA.S_mo_495466

universe u

open MvPolynomial Set
open scoped Topology BigOperators Matrix

noncomputable section

variable {K : Type*} [NontriviallyNormedField K]
variable {vars : Type*} [Fintype vars]

private def polynomialDerivative (p : MvPolynomial vars K) (x : vars → K) :
    (vars → K) →L[K] K :=
  ∑ j, eval x (pderiv j p) • ContinuousLinearMap.proj j

private theorem polynomialDerivative_apply (p : MvPolynomial vars K) (x v : vars → K) :
    polynomialDerivative p x v = ∑ j, eval x (pderiv j p) * v j := by
  simp [polynomialDerivative]

private theorem hasFDerivAt_eval (p : MvPolynomial vars K) (x : vars → K) :
    HasFDerivAt (fun y => eval y p) (polynomialDerivative p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [show polynomialDerivative (C c) x = 0 by
          ext v
          simp [polynomialDerivative_apply]]
      rw [show (fun y : vars → K => eval y (C c)) = fun _ => c by ext y; simp]
      exact hasFDerivAt_const c x
  | add p q hp hq =>
      rw [show polynomialDerivative (p + q) x =
        polynomialDerivative p x + polynomialDerivative q x by
          ext v
          simp [polynomialDerivative_apply, add_mul, Finset.sum_add_distrib]]
      rw [show (fun y : vars → K => eval y (p + q)) =
        (fun y => eval y p) + (fun y => eval y q) from funext fun y => map_add (eval y) p q]
      exact hp.add hq
  | mul_X p j hp =>
      let proj : (vars → K) →L[K] K := ContinuousLinearMap.proj j
      rw [show polynomialDerivative (p * X j) x =
        (eval x p) • proj + x j • polynomialDerivative p x by
          ext v
          simp only [polynomialDerivative_apply, pderiv_mul, map_add, map_mul, eval_X,
            add_apply, smul_apply, smul_eq_mul]
          trans (∑ i, (eval x (pderiv i p) * x j) * v i) +
            ∑ i, (eval x (pderiv i (X j)) * eval x p) * v i
          · simp [add_mul, Finset.sum_add_distrib, mul_comm (eval x p)]
          · simp [proj, pderiv_X, Pi.single_apply, ite_mul, eq_comm (a := j), add_comm]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring]
      rw [show (fun y : vars → K => eval y (p * X j)) =
        (fun y => eval y p) * (fun y => y j) by ext y; simp]
      exact hp.mul (hasFDerivAt_apply (𝕜 := K) j x)

private theorem analyticOpenInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
    {f : E → F} {x : E} {d : E →L[K] F}
    (h : AnalyticAt K f x) (hd : HasFDerivAt f d x) (hb : Function.Bijective d) :
    ∃ H : OpenPartialHomeomorph E F, ⇑H = f ∧ x ∈ H.source ∧
      AnalyticAt K ⇑H.symm (f x) := by
  let D : E ≃L[K] F := ContinuousLinearEquiv.ofBijective d
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  obtain ⟨p, hp⟩ := h
  have he : continuousMultilinearCurryFin1 K E F (p 1) = (D : E →L[K] F) :=
    hp.hasStrictFDerivAt.hasFDerivAt.unique hd
  have hs : HasStrictFDerivAt f (D : E →L[K] F) x :=
    he ▸ hp.hasStrictFDerivAt
  let H := hs.toOpenPartialHomeomorph f
  have hx : x ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨H, rfl, hx, ?_⟩
  exact (H.hasFPowerSeriesAt_symm hx hp
    ((continuousMultilinearCurryFin1 K E F).eq_symm_apply.mpr he)).analyticAt

private theorem polynomialChart {σ : Type*} [Fintype σ] [DecidableEq σ] [CompleteSpace K]
    {g : ℕ} (c : σ ⊕ Fin g ≃ vars) (r : σ → MvPolynomial vars K) (a : vars → K)
    (hdet : IsUnit (Matrix.of (fun i j : σ => eval a (pderiv (c (.inl j)) (r i)))).det) :
    ∃ H : OpenPartialHomeomorph (vars → K) ((Fin g → K) × (σ → K)),
      (∀ y, H y = (fun i => y (c (.inr i)) - a (c (.inr i)), fun j => eval y (r j))) ∧
      a ∈ H.source ∧ AnalyticAt K ⇑H.symm (H a) := by
  classical
  let d₁ : (vars → K) →L[K] (Fin g → K) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (c (.inr i)))
  let d₂ : (vars → K) →L[K] (σ → K) :=
    ContinuousLinearMap.pi (fun j => polynomialDerivative (r j) a)
  let d := d₁.prod d₂
  let Hfun : (vars → K) → (Fin g → K) × (σ → K) :=
    fun y => (d₁ y - d₁ a, fun j => eval y (r j))
  have hder : HasFDerivAt Hfun d a := by
    exact (d₁.hasFDerivAt.sub_const _).prodMk
      (hasFDerivAt_pi.mpr fun j => hasFDerivAt_eval (r j) a)
  have hana : AnalyticAt K Hfun a :=
    ((d₁.analyticAt a).sub analyticAt_const).prod
      (analyticAt_pi_iff.mpr fun i => (AnalyticOnNhd.eval_mvPolynomial (r i) a (Set.mem_univ a)))
  have hker : ∀ v : vars → K, d v = 0 → v = 0 := by
    intro v hv
    have hv₁ : ∀ i : Fin g, v (c (.inr i)) = 0 :=
      fun i => congr_fun (congrArg Prod.fst hv) i
    have hv₂ : ∀ i : σ, polynomialDerivative (r i) a v = 0 :=
      fun i => congr_fun (congrArg Prod.snd hv) i
    let J : Matrix σ σ K := Matrix.of (fun i j => eval a (pderiv (c (.inl j)) (r i)))
    let w : σ → K := fun i => v (c (.inl i))
    have hw : J.mulVec w = 0 := by
      ext i
      have he := hv₂ i
      rw [polynomialDerivative_apply, ← c.sum_comp, Fintype.sum_sum_type] at he
      simpa [J, w, Matrix.mulVec, dotProduct, hv₁] using he
    have hw₀ : w = 0 := by
      by_contra hn
      exact hdet.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hn, hw⟩)
    ext j
    obtain ⟨i, rfl⟩ := c.surjective j
    cases i with
    | inl i => exact congr_fun hw₀ i
    | inr i => exact hv₁ i
  have hinj : Function.Injective d := by
    intro x y h
    exact sub_eq_zero.mp (hker (x-y) (by rw [map_sub, h, sub_self]))
  have hdim : Module.finrank K (vars → K) =
      Module.finrank K ((Fin g → K) × (σ → K)) := by
    have hc := Fintype.card_congr c
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    simpa [add_comm] using hc.symm
  have hsurj : Function.Surjective d :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := d.toLinearMap)).mp hinj
  obtain ⟨H, hH, ha, hInv⟩ := analyticOpenInverse hana hder ⟨hinj, hsurj⟩
  exact ⟨H, fun y => congr_fun hH y, ha, hH ▸ hInv⟩

private theorem presentationPoint {R vars σ : Type*} [CommRing R] [Algebra K R]
    (P : Algebra.Presentation K R vars σ) (y : vars → K) (hy : ∀ i, eval y (P.relation i) = 0) :
    ∃ x : R →ₐ[K] K, ∀ i, x (P.val i) = y i := by
  let q := P.quotientEquiv.restrictScalars K
  let f := Ideal.Quotient.liftₐ P.ker (aeval y) (by
    intro a ha
    rw [← P.span_range_relation_eq_ker] at ha
    exact (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hy i) :
      Ideal.span (Set.range P.relation) ≤ RingHom.ker (aeval y)) ha)
  refine ⟨f.comp q.symm, fun i => ?_⟩
  change f (q.symm (P.val i)) = y i
  have hq : q (Ideal.Quotient.mk P.ker (X i)) = P.val i := by
    change P.quotientEquiv _ = _
    rw [P.quotientEquiv_mk, P.algebraMap_apply, aeval_X]
  rw [← hq, AlgEquiv.symm_apply_apply]
  exact aeval_X y i

private theorem affineExpansion
    {K R : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [LocallyCompactSpace K] [CommRing R] [Algebra K R] {g : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension g K R]
    (e : R →ₐ[K] K) (f : R) : HasLocalExpansion g e f := by
  classical
  letI : CompleteSpace K := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  obtain ⟨τ, σ, _, _, Q, hQ⟩ := Algebra.IsStandardSmoothOfRelativeDimension.out (R := K) (S := R) (n := g)
  letI := Fintype.ofFinite τ
  letI := Fintype.ofFinite σ
  let n := Fintype.card τ
  let P := Q.reindex (Fintype.equivFin τ).symm (Equiv.refl σ)
  let W := {i : Fin n // i ∉ Set.range P.map}
  let c₀ : σ ⊕ W ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective P.map P.map_inj) (Equiv.refl W)).trans
      (Equiv.sumCompl (· ∈ Set.range P.map))
  have hcard : Fintype.card W = g := by
    have h := Fintype.card_congr c₀
    have hdim : n - Fintype.card σ = g := by
      simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card, n] using hQ
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  let c : σ ⊕ Fin g ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl σ) (Fintype.equivFinOfCardEq hcard).symm).trans c₀
  have hc (i : σ) : c (.inl i) = P.map i := rfl
  let embed (x : R →ₐ[K] K) (i : Fin n) := x (P.val i)
  let coord (x : R →ₐ[K] K) (i : Fin g) := embed x (c (.inr i)) - embed e (c (.inr i))
  have heval (x : R →ₐ[K] K) (p : MvPolynomial (Fin n) K) :
      eval (embed x) p = x (aeval P.val p) :=
    (MvPolynomial.comp_aeval_apply P.val x p).symm
  have hrel (x : R →ₐ[K] K) (i : σ) : eval (embed x) (P.relation i) = 0 := by
    rw [heval, P.aeval_val_relation, map_zero]
  let M := P.toPreSubmersivePresentation.jacobiMatrix
  let J : Matrix σ σ K :=
    Matrix.of (fun i j => eval (embed e) (pderiv (c (.inl j)) (P.relation i)))
  have hJ : J = ((aeval (embed e)).mapMatrix M)ᵀ := by
    ext i j
    simp [J, M, hc, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  have hdet : IsUnit J.det := by
    rw [hJ, Matrix.det_transpose, ← AlgHom.map_det]
    change IsUnit (eval (embed e) M.det)
    rw [heval, ← P.algebraMap_apply, ← P.toPreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact P.jacobian_isUnit.map e.toRingHom
  obtain ⟨H, hH, hsource, hanalytic⟩ := polynomialChart c P.relation (embed e) hdet
  have hHe (x : R →ₐ[K] K) : H (embed x) = (coord x, 0) := by
    rw [hH]
    exact Prod.ext rfl (funext (hrel x))
  have hH0 : H (embed e) = (0, 0) := by
    rw [hHe]
    exact Prod.ext (funext fun i => sub_self (embed e (c (.inr i)))) rfl
  let slice (z : Fin g → K) : (Fin g → K) × (σ → K) := (z, 0)
  let V := slice ⁻¹' H.target
  let chartInv (z : Fin g → K) := H.symm (slice z)
  obtain ⟨p, hp⟩ := P.aeval_val_surjective f
  let value (z : Fin g → K) := eval (chartInv z) p
  have hslice : AnalyticAt K slice 0 :=
    ((ContinuousLinearMap.id K (Fin g → K)).analyticAt 0).prod analyticAt_const
  have hinv : AnalyticAt K chartInv 0 := by
    change AnalyticAt K (⇑H.symm) (H (embed e)) at hanalytic
    rw [hH0] at hanalytic
    have h : AnalyticAt K (⇑H.symm) (slice 0) := hanalytic
    exact h.comp (f := slice) hslice
  obtain ⟨series, hs⟩ : AnalyticAt K value 0 :=
    (AnalyticOnNhd.eval_mvPolynomial p _ (Set.mem_univ _)).comp hinv
  have hleftInv (x : R →ₐ[K] K) (hx : embed x ∈ H.source) :
      chartInv (coord x) = embed x := by
    change H.symm (coord x, 0) = _
    rw [← hHe, H.left_inv hx]
  have hembed : Function.Injective embed := by
    intro x y h
    apply AlgHom.ext
    intro r
    obtain ⟨q, rfl⟩ := P.aeval_val_surjective r
    rw [← heval, ← heval, h]
  refine ⟨n, P.val, fun i => P.val (c (.inr i)), ?_, H.source, V, H.open_source,
    hsource, H.open_target.preimage (by fun_prop), ?_, ?_, chartInv, value, series,
    hinv, hs, ?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    exact P.aeval_val_surjective
  · show (0, 0) ∈ H.target
    rw [← hH0]
    exact H.map_source hsource
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      show (coord x, 0) ∈ H.target
      rw [← hHe]
      exact H.map_source hx
    · intro x hx y hy hxy
      change coord x = coord y at hxy
      apply hembed
      rw [← hleftInv x hx, ← hleftInv y hy, hxy]
    · intro z hz
      change slice z ∈ H.target at hz
      have hright : H (chartInv z) = slice z := H.right_inv hz
      obtain ⟨x, hx⟩ := presentationPoint P.toPresentation (chartInv z)
        (by intro i; exact congr_fun (congrArg Prod.snd ((hH _).symm.trans hright)) i)
      have hx' : embed x = chartInv z := funext hx
      refine ⟨x, ?_, ?_⟩
      · change embed x ∈ H.source
        rw [hx']
        exact H.map_target hz
      · exact congrArg Prod.fst ((hHe x).symm.trans (hx' ▸ hright))
  · intro x hx
    refine ⟨hleftInv x hx, ?_⟩
    change eval (chartInv (coord x)) p = x f
    rw [hleftInv x hx, heval, hp]

end

theorem OMA.solution : type_of% @OMA.S_mo_495466.main := by
  classical
  intro K _ _ _ A _ _ g _ _ _ L hL F
  let S := Spec (CommRingCat.of K)
  let unitPt : S ⟶ A.left := η[A].left
  let x : A.left := unitPt default
  obtain ⟨R₀, j₀, hj₀, hx₀, ⟨frame₀⟩⟩ := hL x
  letI : IsOpenImmersion j₀ := hj₀
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := g) (f := A.hom) x
  have hUtop : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (A.hom x)]
    exact hVU hxV
  subst U
  have hW₀ : IsAffineOpen j₀.opensRange := isAffineOpen_opensRange j₀
  have hxy : x ∈ V ⊓ j₀.opensRange := ⟨hxV, hx₀⟩
  obtain ⟨r, s, hrs, hx⟩ := exists_basicOpen_le_affine_inter hV hW₀ x hxy
  let W := A.left.basicOpen r
  have hW : IsAffineOpen W := hV.basicOpen r
  let R := Γ(A.left, W)
  let j : Spec R ⟶ A.left := hW.fromSpec
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  have hWj : Set.range j = (W : Set A.left) := hW.range_fromSpec
  have hjj₀ : Set.range j ⊆ Set.range j₀ := by
    rw [hWj]
    exact hrs.trans_le (A.left.basicOpen_le s)
  let k := IsOpenImmersion.lift j₀ j hjj₀
  have hk : k ≫ j₀ = j := IsOpenImmersion.lift_fac j₀ j hjj₀
  haveI : IsOpenImmersion (k ≫ j₀) := hk ▸ ‹IsOpenImmersion j›
  haveI : IsOpenImmersion k := IsOpenImmersion.of_comp k j₀
  let frame : L.restrict j ≅ SheafOfModules.unit (Spec R).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorCongr hk.symm).app L ≪≫
      (Scheme.Modules.restrictFunctorComp k j₀).app L ≪≫
      (Scheme.Modules.restrictFunctor k).mapIso frame₀ ≪≫
      Scheme.Modules.restrictUnitIso k
  let topIso := Scheme.ΓSpecIso (CommRingCat.of K)
  let appW := A.hom.appLE ⊤ W (by simp)
  let a : K →+* R := (topIso.inv ≫ appW).hom
  letI : Algebra K R := a.toAlgebra
  have hjA : j ≫ A.hom = Spec.map (CommRingCat.ofHom a) := by
    change hW.fromSpec ≫ A.hom = Spec.map (topIso.inv ≫ appW)
    rw [Spec.map_comp]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec A.hom (isAffineOpen_top S) hW
      (by simp)).symm.trans (by rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv])
  have huA : unitPt ≫ A.hom = 𝟙 S := Over.w (η[A])
  have hxp : Set.range unitPt ⊆ Set.range j := by
    rw [hWj]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (default : S)]
    exact hx
  let p := IsOpenImmersion.lift j unitPt hxp
  have hp : p ≫ j = unitPt := IsOpenImmersion.lift_fac j unitPt hxp
  let b : R ⟶ CommRingCat.of K := Spec.preimage p
  have hb : Spec.map b = p := Spec.map_preimage p
  have hab : CommRingCat.ofHom a ≫ b = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← hjA, ← Category.assoc, hp, huA, Spec.map_id]
  let e : R →ₐ[K] K := {
    toRingHom := b.hom
    commutes' := fun z => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hab) z }
  refine ⟨R, a, j, ‹IsOpenImmersion j›, hjA, e, frame, ?_, ?_⟩
  · change Spec.map b ≫ j = unitPt
    rw [hb, hp]
  haveI : IsLocalization.Away r R := hV.isLocalization_basicOpen r
  have hstdW : RingHom.IsStandardSmoothOfRelativeDimension g appW.hom := by
    have h := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway g).2
      R r _ hstd
    convert h using 1
    change appW.hom = (A.hom.appLE ⊤ V hVU ≫
      A.left.presheaf.map (homOfLE (A.left.basicOpen_le r)).op).hom
    rw [Scheme.Hom.appLE_map]
  have ha : RingHom.IsStandardSmoothOfRelativeDimension g a :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := g)).right
      appW.hom topIso.symm.commRingCatIsoToRingEquiv hstdW
  exact @affineExpansion K R _ _ _ _ a.toAlgebra g ha e (sectionCoefficient L F j frame)
