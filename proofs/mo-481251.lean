import OMAStatements.S_mo_481251

/- Crux: For every universe u and every field k : Type u of characteristic zero,
let A be the k-subalgebra of MvPolynomial (Fin 2) k fixed by simultaneous
negation of its two variables. For the prime ideal p of A given by the kernel
of evaluation at (0, 0), the k-algebra Localization.AtPrime p is not
formally smooth. -/

open Filter Metric Set Polynomial
open scoped Topology NNReal

private abbrev Plane := MvPolynomial (Fin 2) ℂ
private def coordinates (x y : ℂ) : Fin 2 → ℂ := ![x, y]

private theorem coords_eta (v : Fin 2 → ℂ) : coordinates (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

private theorem contDiff_eval {n : WithTop ℕ∞} (p : Plane) :
    ContDiff ℂ n (fun x : ℂ × ℂ => MvPolynomial.eval (coordinates x.1 x.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const (c := c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa [coordinates] using hp.mul contDiff_fst
    · simpa [coordinates] using hp.mul contDiff_snd

universe v

private abbrev Points (B : Type v) [CommRing B] [Algebra ℂ B] := B →ₐ[ℂ] ℂ

section

variable {B : Type v} [CommRing B] [Algebra ℂ B]

private noncomputable instance : TopologicalSpace (Points B) :=
  .induced (fun e : Points B => (e : B → ℂ)) inferInstance

private theorem points_embedding :
    Topology.IsEmbedding (fun e : Points B => (e : B → ℂ)) :=
  ⟨⟨rfl⟩, fun _ _ h => AlgHom.ext (congrFun h)⟩

private theorem points_closedEmbedding :
    Topology.IsClosedEmbedding (fun e : Points B => (e : B → ℂ)) := by
  refine ⟨points_embedding, ?_⟩
  have hrange :
      range (fun e : Points B => (e : B → ℂ)) =
        {f | f 0 = 0} ∩ {f | f 1 = 1} ∩
        (⋂ x, ⋂ y, {f | f (x + y) = f x + f y}) ∩
        (⋂ x, ⋂ y, {f | f (x * y) = f x * f y}) ∩
        (⋂ c : ℂ, {f | f (algebraMap ℂ B c) = c}) := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨⟨⟨⟨e.map_zero, e.map_one⟩, e.map_add⟩, e.map_mul⟩, e.commutes⟩
    · rintro ⟨⟨⟨⟨h0, h1⟩, ha⟩, hm⟩, hc⟩
      refine ⟨
        { toFun := f
          map_zero' := h0
          map_one' := h1
          map_add' := ha
          map_mul' := hm
          commutes' := hc }, rfl⟩
  rw [hrange]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_).inter ?_ |>.inter ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x * y)) ((continuous_apply x).mul (continuous_apply y))
  · exact isClosed_iInter fun c => isClosed_eq (continuous_apply _) continuous_const

private instance : T2Space (Points B) := points_embedding.t2Space

private theorem continuous_point_eval (b : B) : Continuous (fun e : Points B => e b) :=
  (continuous_apply b).comp points_embedding.continuous

variable [Algebra Plane B] [IsScalarTower ℂ Plane B]

private noncomputable def project (e : Points B) : ℂ × ℂ :=
  (e (algebraMap Plane B (MvPolynomial.X 0)), e (algebraMap Plane B (MvPolynomial.X 1)))

private theorem continuous_project : Continuous (project : Points B → _) :=
  (continuous_point_eval _).prodMk (continuous_point_eval _)

private theorem project_eval (e : Points B) (p : Plane) :
    e (algebraMap Plane B p) = MvPolynomial.eval (coordinates (project e).1 (project e).2) p := by
  have h : e.comp (IsScalarTower.toAlgHom ℂ Plane B) =
      MvPolynomial.aeval (coordinates (project e).1 (project e).2) := by
    ext i
    fin_cases i <;> simp [coordinates, project]
  exact DFunLike.congr_fun h p

private theorem eval_isRoot (e : Points B) {b : B} {p : Plane[X]}
    (h : Polynomial.aeval b p = 0) :
    (p.map (MvPolynomial.eval (coordinates (project e).1 (project e).2))).IsRoot (e b) := by
  have hh := congrArg e h
  rw [map_zero, Polynomial.aeval_def] at hh
  change e.toRingHom (p.eval₂ (algebraMap Plane B) b) = 0 at hh
  rw [Polynomial.hom_eval₂] at hh
  have he : e.toRingHom.comp (algebraMap Plane B) =
      MvPolynomial.eval (coordinates (project e).1 (project e).2) := RingHom.ext (project_eval e)
  rw [he] at hh
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  exact hh

private theorem points_nonempty [Nontrivial B] [Algebra.FiniteType ℂ B] : Nonempty (Points B) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI : Field (B ⧸ I) := Ideal.Quotient.field I
  haveI : Module.Finite ℂ (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℂ _
  haveI : Algebra.IsAlgebraic ℂ (B ⧸ I) := Algebra.isAlgebraic_iff_isIntegral.mpr inferInstance
  exact ⟨(IsAlgClosed.lift : (B ⧸ I) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ I)⟩

private theorem project_proper [Module.Finite Plane B] :
    IsProperMap (project : Points B → _) := by
  classical
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_project, fun {K} hK => ?_⟩
  let F : (B → ℂ) → ℂ × ℂ := fun e =>
    (e (algebraMap Plane B (MvPolynomial.X 0)), e (algebraMap Plane B (MvPolynomial.X 1)))
  have hF : Continuous F := (continuous_apply _).prodMk (continuous_apply _)
  have hex (b : B) : ∃ C : ℝ, ∀ e : Points B, project e ∈ K → ‖e b‖ ≤ C := by
    obtain ⟨p, hp, hb⟩ := IsIntegral.of_finite Plane b
    let S := Finset.range p.natDegree
    have hcoeff (i : ℕ) : ∃ C : ℝ≥0, ∀ x ∈ K,
        ‖MvPolynomial.eval (coordinates x.1 x.2) (p.coeff i)‖₊ ≤ C := by
      obtain ⟨C, hC⟩ := hK.bddAbove_image
        ((contDiff_eval (n := 1) (p.coeff i)).continuous.nnnorm.continuousOn)
      exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
    choose C hC using hcoeff
    refine ⟨((S.sup C + 1 : ℝ≥0) : ℝ), fun e he => ?_⟩
    let g := MvPolynomial.eval (coordinates (project e).1 (project e).2)
    let q := p.map g
    have hq : q.Monic := hp.map g
    have hroot : q.IsRoot (e b) := eval_isRoot e hb
    have hqD : q.natDegree = p.natDegree := hp.natDegree_map g
    have hbound : q.cauchyBound ≤ S.sup C + 1 := by
      rw [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one, hqD]
      rw [add_le_add_iff_right]
      apply Finset.sup_le
      intro i hi
      rw [show q.coeff i = g (p.coeff i) from Polynomial.coeff_map _ _]
      exact (hC i _ he).trans (Finset.le_sup (f := C) hi)
    exact (hroot.norm_lt_cauchyBound hq.ne_zero).le.trans hbound
  choose C hC using hex
  let Q : Set (B → ℂ) := univ.pi (fun b => closedBall (0 : ℂ) (C b))
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : IsCompact (Q ∩ F ⁻¹' K) := hQ.inter_right (hK.isClosed.preimage hF)
  convert points_closedEmbedding.isCompact_preimage hc using 1
  ext e
  constructor
  · intro he
    refine ⟨?_, he⟩
    exact fun b _ => by simpa [mem_closedBall, dist_zero_right] using hC b e he
  · exact fun he => he.2

end

private noncomputable def polyAt (p : Plane[X]) (xz : (ℂ × ℂ) × ℂ) : ℂ :=
  Polynomial.eval xz.2 (p.map (MvPolynomial.eval (coordinates xz.1.1 xz.1.2)))

private theorem contDiff_polyAt {n : WithTop ℕ∞} (p : Plane[X]) :
    ContDiff ℂ n (polyAt p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp [polyAt]
  | monomial j a =>
    rw [show polyAt (Polynomial.monomial j a) =
      (fun xz : (ℂ × ℂ) × ℂ => MvPolynomial.eval (coordinates xz.1.1 xz.1.2) a * xz.2 ^ j) by
        funext x
        simp [polyAt]]
    exact ((contDiff_eval a).comp contDiff_fst).mul (contDiff_snd.pow j)

private theorem simple_root (p : Plane[X]) (x : ℂ × ℂ) (z : ℂ)
    (hp : polyAt p (x, z) = 0) (hp' : polyAt p.derivative (x, z) ≠ 0) :
    ∃ g : (ℂ × ℂ) → ℂ, g x = z ∧ ContDiffAt ℂ 1 g x ∧
      (∀ᶠ y in 𝓝 x, polyAt p (y, g y) = 0) ∧
      (∀ᶠ w in 𝓝 (x, z), polyAt p w = 0 ↔ g w.1 = w.2) := by
  let D := fderiv ℂ (polyAt p) (x, z)
  let I := ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ
  have hpD : HasFDerivAt (polyAt p) D (x, z) :=
    (contDiff_polyAt (n := 1) p).differentiable (by decide) |>.differentiableAt.hasFDerivAt
  have hline : HasFDerivAt (fun w : ℂ => (x, w)) I z := by
    exact (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
  have hcomp : HasFDerivAt (fun w : ℂ => polyAt p (x, w)) (D.comp I) z := hpD.comp z hline
  let q := p.map (MvPolynomial.eval (coordinates x.1 x.2))
  have hval : q.derivative.eval z = polyAt p.derivative (x, z) := by
    simp only [polyAt, q, Polynomial.derivative_map]
  have hderiv := q.hasDerivAt z
  have hD : (D.comp I) 1 = polyAt p.derivative (x, z) := by
    rw [← hval]
    exact DFunLike.congr_fun (hcomp.unique hderiv.hasFDerivAt) 1 |>.trans (by simp)
  let a := Units.mk0 (polyAt p.derivative (x, z)) hp'
  have hInv : (D.comp I).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) a, ?_⟩
    ext
    simp [a, smul_eq_mul, hD]
  have hcd := (contDiff_polyAt (n := 1) p).contDiffAt (x := (x, z))
  refine ⟨hcd.implicitFunction (by decide) hInv,
    hcd.implicitFunction_apply_self _ _, hcd.contDiffAt_implicitFunction _ _, ?_, ?_⟩
  · simpa only [hp] using hcd.eventually_apply_implicitFunction (by decide) hInv
  · simpa only [hp] using hcd.eventually_apply_eq_iff_implicitFunction (by decide) hInv

section Chart

variable {B : Type v} [CommRing B] [Algebra ℂ B] [Algebra Plane B] [IsScalarTower ℂ Plane B]

private noncomputable def evalAt (x : ℂ × ℂ) : Plane →+* ℂ :=
  MvPolynomial.eval (coordinates x.1 x.2)

private noncomputable abbrev PointOver (D : Type*) [CommRing D] [Algebra Plane D]
    (x : ℂ × ℂ) :=
  letI : Algebra Plane ℂ := (evalAt x).toAlgebra
  D →ₐ[Plane] ℂ

private noncomputable def pointOver (e : Points B) : PointOver B (project e) := by
  letI : Algebra Plane ℂ := (evalAt (project e)).toAlgebra
  exact { __ := e.toRingHom, commutes' := project_eval e }

private noncomputable def pointUnder (x : ℂ × ℂ) (e : PointOver B x) : Points B := by
  letI : Algebra Plane ℂ := (evalAt x).toAlgebra
  refine { __ := e.toRingHom, commutes' := ?_ }
  intro c
  rw [IsScalarTower.algebraMap_apply ℂ Plane B]
  change e (algebraMap Plane B (algebraMap ℂ Plane c)) = c
  rw [e.commutes]
  exact MvPolynomial.eval_C _

private theorem project_under (x : ℂ × ℂ) (e : PointOver B x) : project (pointUnder x e) = x := by
  letI : Algebra Plane ℂ := (evalAt x).toAlgebra
  have he (i : Fin 2) :
      e (algebraMap Plane B (MvPolynomial.X i)) = coordinates x.1 x.2 i := by
    rw [e.commutes]
    exact MvPolynomial.eval_X _
  exact Prod.ext (he 0) (he 1)

private theorem aeval_at (x : ℂ × ℂ) (z : ℂ) (p : Plane[X]) :
    letI : Algebra Plane ℂ := (evalAt x).toAlgebra
    Polynomial.aeval z p = polyAt p (x, z) := by
  letI : Algebra Plane ℂ := (evalAt x).toAlgebra
  rw [Polynomial.aeval_def]
  change p.eval₂ (evalAt x) z = (p.map (evalAt x)).eval z
  exact Polynomial.eval₂_eq_eval_map _

private theorem apply_aeval {D : Type*} [CommRing D] [Algebra Plane D]
    {x : ℂ × ℂ} (e : PointOver D x) (b : D) (q : Plane[X]) :
    e (Polynomial.aeval b q) = polyAt q (x, e b) := by
  letI : Algebra Plane ℂ := (evalAt x).toAlgebra
  rw [← Polynomial.aeval_algHom_apply]
  change q.eval₂ (evalAt x) (e b) = (q.map (evalAt x)).eval (e b)
  exact Polynomial.eval₂_eq_eval_map _

private theorem project_chart [Algebra.Etale Plane B] (e : Points B) :
    ∃ g : (ℂ × ℂ) → Points B,
      g (project e) = e ∧
      (∀ᶠ y in 𝓝 (project e), project (g y) = y ∧ ContinuousAt g y) ∧
      (∀ᶠ e' in 𝓝 e, g (project e') = e') ∧
      ∀ b : B, ContDiffAt ℂ 1 (fun y => g y b) (project e) := by
  classical
  let Q := RingHom.ker e.toRingHom
  haveI : Q.IsPrime := RingHom.ker_isPrime e.toRingHom
  haveI : Algebra.IsEtaleAt Plane Q :=
    show (⟨Q, inferInstance⟩ : PrimeSpectrum B) ∈ Algebra.etaleLocus Plane B by
      rw [Algebra.etaleLocus_eq_univ_iff.mpr inferInstance]
      exact mem_univ _
  obtain ⟨f, hf, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := Plane) Q
  let L := Localization.Away f
  let P : StandardEtalePresentation Plane L := hstd.nonempty_standardEtalePresentation.some
  let aBL : B →ₐ[Plane] L := IsScalarTower.toAlgHom Plane B L
  have hf0 : e f ≠ 0 := hf
  let χ (e' : Points B) (hn : e' f ≠ 0) : PointOver L (project e') :=
    letI : Algebra Plane ℂ := (evalAt (project e')).toAlgebra
    IsLocalization.Away.liftAlgHom f (f := pointOver e') (isUnit_iff_ne_zero.mpr hn)
  have χ_apply (e' : Points B) (hn : e' f ≠ 0) (b : B) :
      χ e' hn (aBL b) = e' b := by
    exact IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr hn) b
  let z := χ e hf0 P.x
  have hf_χ (e' : Points B) (hn : e' f ≠ 0) : polyAt P.f (project e', χ e' hn P.x) = 0 := by
    letI : Algebra Plane ℂ := (evalAt (project e')).toAlgebra
    rw [← aeval_at]
    exact (P.hasMap.map (χ e' hn)).1
  have hg_χ : polyAt P.g (project e, z) ≠ 0 := by
    letI : Algebra Plane ℂ := (evalAt (project e)).toAlgebra
    rw [← aeval_at]
    exact (P.hasMap.map (χ e hf0)).2.ne_zero
  have hd_χ : polyAt P.f.derivative (project e, z) ≠ 0 := by
    letI : Algebra Plane ℂ := (evalAt (project e)).toAlgebra
    rw [← aeval_at]
    exact (P.hasMap.map (χ e hf0)).isUnit_derivative_f.ne_zero
  obtain ⟨r, hr, hrd, hrf, hru⟩ := simple_root P.f (project e) z (hf_χ e hf0) hd_χ
  have hgr : ∀ᶠ y in 𝓝 (project e), polyAt P.g (y, r y) ≠ 0 := by
    have ht := (contDiff_polyAt (n := 1) P.g).continuous.continuousAt.comp
      (continuousAt_id.prodMk hrd.continuousAt)
    apply ht.eventually_ne
    change polyAt P.g (project e, r (project e)) ≠ 0
    rwa [hr]
  have hgood : ∀ᶠ y in 𝓝 (project e),
      polyAt P.f (y, r y) = 0 ∧ polyAt P.g (y, r y) ≠ 0 := hrf.and hgr
  let ψ (y : ℂ × ℂ) (hy : polyAt P.f (y, r y) = 0 ∧ polyAt P.g (y, r y) ≠ 0) :
      PointOver L y :=
    letI : Algebra Plane ℂ := (evalAt y).toAlgebra
    (P.P.lift (r y) ⟨by rw [aeval_at]; exact hy.1,
      isUnit_iff_ne_zero.mpr (by rw [aeval_at]; exact hy.2)⟩).comp P.equivRing.toAlgHom
  have ψ_x (y) (hy) : ψ y hy P.x = r y := by
    letI : Algebra Plane ℂ := (evalAt y).toAlgebra
    have hmap : P.P.HasMap (r y) :=
      ⟨by rw [aeval_at]; exact hy.1, isUnit_iff_ne_zero.mpr (by rw [aeval_at]; exact hy.2)⟩
    change P.P.lift (r y) hmap (P.equivRing P.x) = r y
    rw [P.equivRing_x, StandardEtalePair.lift_X]
  let g (y : ℂ × ℂ) : Points B :=
    letI : Algebra Plane ℂ := (evalAt y).toAlgebra
    if hy : polyAt P.f (y, r y) = 0 ∧ polyAt P.g (y, r y) ≠ 0 then
      pointUnder y ((ψ y hy).comp aBL)
    else e
  have hgc (y) (hy) :
      letI : Algebra Plane ℂ := (evalAt y).toAlgebra
      g y = pointUnder y ((ψ y hy).comp aBL) := dif_pos hy
  have hgp : ∀ᶠ y in 𝓝 (project e), project (g y) = y := by
    filter_upwards [hgood] with y hy
    rw [hgc y hy, project_under]
  have hcenter : g (project e) = e := by
    letI : Algebra Plane ℂ := (evalAt (project e)).toAlgebra
    rw [hgc _ hgood.self_of_nhds]
    have h : ψ (project e) hgood.self_of_nhds = χ e hf0 :=
      P.hom_ext ((ψ_x (project e) hgood.self_of_nhds).trans hr)
    rw [h]
    ext b
    exact χ_apply e hf0 b
  have hg_formula (b : B) : ∃ q : Plane[X], ∃ n : ℕ,
      ∀ y (hy : polyAt P.f (y, r y) = 0 ∧ polyAt P.g (y, r y) ≠ 0),
        g y b = polyAt q (y, r y) / polyAt P.g (y, r y) ^ n := by
    obtain ⟨q, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x (aBL b)
    refine ⟨q, n, fun y hy => ?_⟩
    rw [hgc y hy]
    change ψ y hy (aBL b) = _
    apply (eq_div_iff (pow_ne_zero _ hy.2)).mpr
    have he := congrArg (fun w => ψ y hy w) h
    simpa only [map_mul, map_pow, apply_aeval, ψ_x] using he
  have hgcd : ∀ᶠ y in 𝓝 (project e),
      ∀ b : B, ContDiffAt ℂ 1 (fun y => g y b) y := by
    filter_upwards [eventually_eventually_nhds.mpr hgood, hrd.eventually (by decide)] with y hy hy'
    intro b
    obtain ⟨q, n, hq⟩ := hg_formula b
    have hp (p : Plane[X]) : ContDiffAt ℂ 1 (fun y => polyAt p (y, r y)) y :=
      (contDiff_polyAt (n := 1) p).contDiffAt.comp y (contDiffAt_id.prodMk hy')
    apply ((hp q).div ((hp P.g).pow n) (pow_ne_zero _ hy.self_of_nhds.2)).congr_of_eventuallyEq
    filter_upwards [hy] with x hx using hq x hx
  have hgl : ∀ᶠ e' in 𝓝 e, g (project e') = e' := by
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj f (S := L) P.x
    let w (e' : Points B) : ℂ := e' b / e' f ^ n
    have hew (e' : Points B) (hn : e' f ≠ 0) : χ e' hn P.x = w e' := by
      apply (eq_div_iff (pow_ne_zero _ hn)).mpr
      have he := congrArg (fun z => χ e' hn z) hb
      change χ e' hn (P.x * aBL f ^ n) = χ e' hn (aBL b) at he
      simpa only [map_mul, map_pow, χ_apply] using he
    have hw : ContinuousAt w e := (continuous_point_eval b).continuousAt.div
      ((continuous_point_eval f).continuousAt.pow _) (pow_ne_zero _ hf0)
    have hz : (project e, w e) = (project e, z) := Prod.ext rfl (hew e hf0).symm
    have hpair := (continuous_project.continuousAt.prodMk hw).tendsto
    rw [hz] at hpair
    filter_upwards [(continuous_point_eval f).continuousAt.eventually_ne hf0,
      continuous_project.continuousAt.eventually hgood, hpair.eventually hru] with e' hn hy h
    have hrw : r (project e') = χ e' hn P.x := by
      change polyAt P.f (project e', w e') = 0 ↔ r (project e') = w e' at h
      rw [← hew e' hn] at h
      exact h.mp (hf_χ e' hn)
    letI : Algebra Plane ℂ := (evalAt (project e')).toAlgebra
    rw [hgc _ hy]
    have hψ : ψ (project e') hy = χ e' hn := P.hom_ext ((ψ_x (project e') hy).trans hrw)
    rw [hψ]
    ext b'
    exact χ_apply e' hn b'
  refine ⟨g, hcenter, ?_, hgl, hgcd.self_of_nhds⟩
  filter_upwards [hgp, hgcd] with y hy hcd
  refine ⟨hy, points_embedding.isInducing.continuousAt_iff.mpr (continuousAt_pi.mpr ?_)⟩
  exact fun b => (hcd b).continuousAt

end Chart

section Cover

variable {B : Type v} [CommRing B] [Nontrivial B]
    [Algebra ℂ B] [Algebra Plane B] [IsScalarTower ℂ Plane B]
    [Module.Finite Plane B] [Algebra.Etale Plane B]

private theorem project_localHomeomorph : IsLocalHomeomorph (project : Points B → _) := by
  intro e
  obtain ⟨g, hge, hgr, hgl, hd⟩ := project_chart e
  obtain ⟨U, hU, hUo, heU⟩ := _root_.mem_nhds_iff.mp hgl
  have hgc : ContinuousAt g (project e) := hgr.self_of_nhds.2
  have hgU : ∀ᶠ y in 𝓝 (project e), g y ∈ U :=
    hgc.eventually (hUo.mem_nhds (by rwa [hge]))
  obtain ⟨V, hV, hVo, heV⟩ := _root_.mem_nhds_iff.mp (hgr.and hgU)
  refine ⟨{
    toFun := project
    invFun := g
    source := U ∩ project ⁻¹' V
    target := V
    map_source' := fun e' he' => he'.2
    map_target' := fun y hy => ⟨(hV hy).2, by
      change project (g y) ∈ V
      rwa [(hV hy).1.1]⟩
    left_inv' := fun _ he' => hU he'.1
    right_inv' := fun _ hy => (hV hy).1.1
    open_source := hUo.inter (hVo.preimage continuous_project)
    open_target := hVo
    continuousOn_toFun := continuous_project.continuousOn
    continuousOn_invFun := fun _ hy => (hV hy).1.2.continuousWithinAt }, ⟨heU, heV⟩, rfl⟩

private theorem project_cover : IsCoveringMap (project : Points B → _) := by
  have hp : IsProperMap (project : Points B → _) := project_proper
  have hl : IsLocalHomeomorph (project : Points B → _) := project_localHomeomorph
  refine isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => ?_) (by simpa using hl.isLocalHomeomorphOn))
  let S := (project : Points B → _) ⁻¹' ({x} : Set (ℂ × ℂ))
  have hs : (project '' S).Subsingleton :=
    Set.subsingleton_of_subset_singleton (image_preimage_subset _ _)
  have hld : IsLocalHomeomorphOn project S := hl.isLocalHomeomorphOn.mono (subset_univ _)
  haveI : DiscreteTopology S := (hld.isDiscrete_of_image hs.isDiscrete).1
  have hc : IsCompact S := hp.isCompact_preimage isCompact_singleton
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  exact finite_of_compact_of_discrete

private theorem project_differentiable_section :
    ∃ σ : (ℂ × ℂ) → Points B, (∀ x, project (σ x) = x) ∧
      ∀ b : B, Differentiable ℂ (fun x => σ x b) := by
  haveI : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ Plane) inferInstance
  obtain ⟨e⟩ := points_nonempty (B := B)
  haveI : SimplyConnectedSpace (ℂ × ℂ) := SimplyConnectedSpace.ofContractible _
  obtain ⟨σ, ⟨-, hs⟩, -⟩ := project_cover.existsUnique_continuousMap_lifts
    (ContinuousMap.id _) (project e) e rfl
  have hs' (x : ℂ × ℂ) : project (σ x) = x := congrFun hs x
  refine ⟨σ, hs', fun b x => ?_⟩
  obtain ⟨g, -, -, hg, hd⟩ := project_chart (σ x)
  have heq : (fun y => σ y b) =ᶠ[𝓝 x] (fun y => g y b) := by
    filter_upwards [σ.continuous.continuousAt.eventually hg] with y hy
    change g (project (σ y)) = σ y at hy
    rw [hs'] at hy
    exact congrArg (fun e : Points B => e b) hy.symm
  have h := hd b
  rw [hs'] at h
  exact (h.differentiableAt (by decide)).congr_of_eventuallyEq heq

end Cover

open scoped ENNReal BigOperators

private theorem polynomial_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ d) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ z, p.eval z = f z := by
  have hz (n : ℕ) (hn : d < n) : iteratedDeriv n f 0 = 0 := by
    have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((n.factorial : ℝ) * C)
    have hb : ∀ᶠ b : ℕ in atTop,
        ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * C / (b : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with b hb
      have hb' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb'
      have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        (f := f) (c := 0) (R := (b : ℝ)) (C := C * (b : ℝ)^d) n hb0
        ((diffContOnCl_univ.mpr hf).mono (subset_univ _))
        (fun z hz => by
          have hz' : ‖z‖ = (b : ℝ) := by simpa using mem_sphere_iff_norm.mp hz
          rw [← hz']
          exact hbound z (hz'.symm ▸ hb'))
      refine est.trans ?_
      rw [show (n.factorial : ℝ) * (C * (b : ℝ)^d) =
        ((n.factorial : ℝ) * C) * (b : ℝ)^d by ring]
      rw [div_le_div_iff₀ (pow_pos hb0 _) hb0, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' hn)
        (mul_nonneg (Nat.cast_nonneg _) hC)
    exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb)
      (norm_nonneg _))
  let F := cauchyPowerSeries f 0 (1 : ℝ≥0)
  have hF : HasFPowerSeriesOnBall f F 0 ∞ := hf.hasFPowerSeriesOnBall 0 one_pos
  have hzF (n : ℕ) (hn : d < n) : F n (fun _ => 1) = 0 := by
    have he := hF.factorial_smul (1 : ℂ) n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hz _ hn, smul_zero] at he
    simpa [nsmul_eq_mul, Nat.factorial_ne_zero] using he.symm
  refine ⟨∑ n ∈ Finset.range (d + 1), monomial n (F n fun _ => 1), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro n hn
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  · intro z
    have hs := hF.hasSum (y := z) (by simp : z ∈ Metric.eball (0 : ℂ) ∞)
    have hterm (n : ℕ) : F n (fun _ => z) = (F n (fun _ => 1)) * z ^ n := by
      convert (F n).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ)) using 1 <;>
        simp [smul_eq_mul, mul_comm]
    simp only [eval_finsetSum, eval_monomial]
    rw [zero_add] at hs
    rw [← hs.tsum_eq, tsum_eq_sum (s := Finset.range (d + 1))]
    · exact Finset.sum_congr rfl (fun n _ => (hterm n).symm)
    · intro n hn
      rw [hterm, hzF n (by simpa using hn), zero_mul]

private theorem eval_growth {ι : Type*} (p : MvPolynomial ι ℂ) :
    ∃ d : ℕ, ∀ a b : ι → ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ →
        ‖MvPolynomial.eval (fun i => a i * z + b i) p‖ ≤ C * ‖z‖ ^ d := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, fun _ _ => ⟨‖c‖, norm_nonneg _, by simp⟩⟩
  | add p q ihp ihq =>
    obtain ⟨d, hd⟩ := ihp
    obtain ⟨e, he⟩ := ihq
    refine ⟨max d e, fun a b => ?_⟩
    obtain ⟨C, hC, hCp⟩ := hd a b
    obtain ⟨D, hD, hDq⟩ := he a b
    refine ⟨C + D, add_nonneg hC hD, fun z hz => ?_⟩
    let x : ι → ℂ := fun i => a i * z + b i
    calc
      ‖MvPolynomial.eval x (p + q)‖ ≤ ‖MvPolynomial.eval x p‖ + ‖MvPolynomial.eval x q‖ := by
        rw [map_add]
        exact norm_add_le _ _
      _ ≤ C * ‖z‖ ^ max d e + D * ‖z‖ ^ max d e :=
        add_le_add ((hCp z hz).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (le_max_left _ _)) hC))
          ((hDq z hz).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz (le_max_right _ _)) hD))
      _ = (C + D) * ‖z‖ ^ max d e := (add_mul _ _ _).symm
  | mul_X p i ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 1, fun a b => ?_⟩
    obtain ⟨C, hC, hCp⟩ := hd a b
    refine ⟨C * (‖a i‖ + ‖b i‖), by positivity, fun z hz => ?_⟩
    let x : ι → ℂ := fun j => a j * z + b j
    have hx : ‖x i‖ ≤ (‖a i‖ + ‖b i‖) * ‖z‖ := by
      calc
        ‖x i‖ ≤ ‖a i * z‖ + ‖b i‖ := norm_add_le _ _
        _ ≤ ‖a i‖ * ‖z‖ + ‖b i‖ * ‖z‖ := by
          rw [norm_mul]
          exact add_le_add_right (le_mul_of_one_le_right (norm_nonneg (b i)) hz) _
        _ = _ := (add_mul _ _ _).symm
    calc
      ‖MvPolynomial.eval x (p * MvPolynomial.X i)‖ = ‖MvPolynomial.eval x p‖ * ‖x i‖ := by
        rw [map_mul, MvPolynomial.eval_X, norm_mul]
      _ ≤ (C * ‖z‖ ^ d) * ((‖a i‖ + ‖b i‖) * ‖z‖) :=
        mul_le_mul (hCp z hz) hx (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem root_growth {ι : Type*} (p : (MvPolynomial ι ℂ)[X]) (hp : p.Monic) :
    ∃ d : ℕ, ∀ a b : ι → ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z w : ℂ, 1 ≤ ‖z‖ →
        (p.map (MvPolynomial.eval (fun i => a i * z + b i))).IsRoot w →
        ‖w‖ ≤ C * ‖z‖ ^ d := by
  classical
  choose degree hdegree using fun i : ℕ => eval_growth (p.coeff i)
  let S := Finset.range p.natDegree
  let d := S.sup degree
  refine ⟨d, fun a b => ?_⟩
  choose bound hbound hcoeff using fun i : ℕ => hdegree i a b
  let C := ∑ i ∈ S, bound i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hbound i
  refine ⟨C+1, by positivity, fun z w hz hw => ?_⟩
  let g := MvPolynomial.eval (fun i => a i * z + b i)
  let q := p.map g
  have hq : q.Monic := hp.map g
  have hqD := hp.natDegree_map g
  have horig := hw.norm_lt_cauchyBound hq.ne_zero
  have hcb : (q.cauchyBound : ℝ) ≤ C * ‖z‖ ^ d + 1 := by
    have hnonneg : 0 ≤ C * ‖z‖ ^ d := by positivity
    let M : ℝ≥0 := ⟨C * ‖z‖ ^ d, hnonneg⟩
    have hsup : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤ M := by
      apply Finset.sup_le
      intro i hi
      have hiS : i ∈ S := by simpa [q, S, hqD] using hi
      change ‖q.coeff i‖ ≤ C * ‖z‖ ^ d
      rw [show q.coeff i = g (p.coeff i) from Polynomial.coeff_map _ _]
      refine (hcoeff i z hz).trans (mul_le_mul ?_ ?_ (by positivity) hC)
      · exact Finset.single_le_sum (fun j _ => hbound j) hiS
      · exact pow_le_pow_right₀ hz (Finset.le_sup (f := degree) hiS)
    have hsup' : (((Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) : ℝ≥0) : ℝ) ≤ C * ‖z‖ ^ d :=
      hsup
    simpa only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one, NNReal.coe_add,
      NNReal.coe_one] using add_le_add_left hsup' 1
  apply (show ‖w‖ ≤ (q.cauchyBound : ℝ) from horig.le).trans (hcb.trans ?_)
  rw [add_mul, one_mul]
  exact add_le_add_right (one_le_pow₀ hz) _

private theorem polynomial_of_integral_function (f : ℂ → ℂ → ℂ)
    (hd₁ : ∀ y, Differentiable ℂ (fun x => f x y))
    (hd₂ : ∀ x, Differentiable ℂ (f x))
    (p : Plane[X]) (hp : p.Monic)
    (hroot : ∀ x y, (p.map (MvPolynomial.eval (coordinates x y))).IsRoot (f x y)) :
    ∃ q : Plane, ∀ x y, MvPolynomial.eval (coordinates x y) q = f x y := by
  classical
  obtain ⟨d, hd⟩ := root_growth p hp
  have hleft (y : ℂ) : ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ x, q.eval x = f x y := by
    obtain ⟨C, hC, hbound⟩ := hd (coordinates 1 0) (coordinates 0 y)
    refine polynomial_of_growth (hd₁ y) d C hC fun z hz => hbound z (f z y) hz ?_
    convert hroot z y using 3
    funext i
    fin_cases i <;> simp [coordinates]
  have hright (x : ℂ) : ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ y, q.eval y = f x y := by
    obtain ⟨C, hC, hbound⟩ := hd (coordinates 0 1) (coordinates x 0)
    refine polynomial_of_growth (hd₂ x) d C hC fun z hz => hbound z (f x z) hz ?_
    convert hroot x z using 3
    funext i
    fin_cases i <;> simp [coordinates]
  let S := Finset.range (d + 1)
  let nodes : ℕ → ℂ := fun i => i
  have hinj : Set.InjOn nodes S := fun i _ j _ h => Nat.cast_injective h
  choose left hleftdeg hleftval using hleft
  choose right hrightdeg hrightval using hright
  have hrightI (x : ℂ) : right x = Lagrange.interpolate S nodes (fun i => f x (nodes i)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ (fun i _ => hrightval x _)
    rw [show S.card = d + 1 by simp [S]]
    exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast (Nat.lt_succ_of_le (hrightdeg x)))
  let q : Plane := ∑ i ∈ S,
    Polynomial.aeval (MvPolynomial.X 0) (left (nodes i)) *
      Polynomial.aeval (MvPolynomial.X 1) (Lagrange.basis S nodes i)
  refine ⟨q, fun x y => ?_⟩
  dsimp only [q]
  rw [← hrightval x y, hrightI, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [map_sum, map_mul, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hleftval (nodes i) x]
  have hev (j : Fin 2) (q : ℂ[X]) :
      MvPolynomial.eval (coordinates x y) (Polynomial.aeval (MvPolynomial.X j) q) =
        q.eval (coordinates x y j) := by
    let e := MvPolynomial.aeval (R := ℂ) (coordinates x y)
    change e (Polynomial.aeval (MvPolynomial.X j) q) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]
  rw [hev, hev]
  rfl

private theorem retract_of_differentiable_section {B : Type v} [CommRing B] [Algebra ℂ B]
    [Algebra Plane B] [IsScalarTower ℂ Plane B] [Module.Finite Plane B]
    (σ : (ℂ × ℂ) → Points B) (hσ : ∀ x, project (σ x) = x)
    (hcd : ∀ b : B, Differentiable ℂ (fun x => σ x b)) : Nonempty (B →ₐ[Plane] Plane) := by
  have hpoly (b : B) : ∃ q : Plane, ∀ x y,
      MvPolynomial.eval (coordinates x y) q = σ (x, y) b := by
    obtain ⟨p, hp, hb⟩ := IsIntegral.of_finite Plane b
    refine polynomial_of_integral_function (fun x y => σ (x, y) b) ?_ ?_ p hp ?_
    · intro y
      exact (hcd b).comp (differentiable_id.prodMk (differentiable_const y))
    · intro x
      exact (hcd b).comp ((differentiable_const x).prodMk differentiable_id)
    · intro x y
      have h := eval_isRoot (σ (x, y)) hb
      rw [hσ] at h
      exact h
  choose q hq using hpoly
  have hfunext {p r : Plane} (h : ∀ x y, MvPolynomial.eval (coordinates x y) p =
      MvPolynomial.eval (coordinates x y) r) : p = r :=
    MvPolynomial.funext fun w => by rw [← coords_eta w]; exact h _ _
  refine ⟨{
    toFun := q
    map_zero' := hfunext fun x y => by simp [hq]
    map_one' := hfunext fun x y => by simp [hq]
    map_add' := fun b c => hfunext fun x y => by simp [hq]
    map_mul' := fun b c => hfunext fun x y => by simp [hq]
    commutes' := fun p => hfunext fun x y => by
      rw [hq, project_eval, hσ]
      rfl }⟩

private theorem affine_plane_retract {B : Type v} [CommRing B] [Nontrivial B]
    [Algebra Plane B] [Module.Finite Plane B] [Algebra.Etale Plane B] :
    Nonempty (B →ₐ[Plane] Plane) := by
  letI : Algebra ℂ B := ((algebraMap Plane B).comp (algebraMap ℂ Plane)).toAlgebra
  letI : IsScalarTower ℂ Plane B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨σ, hσ, hd⟩ := project_differentiable_section (B := B)
  exact retract_of_differentiable_section σ hσ hd


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped AlgebraicGeometry
open IsLocalRing

universe u

private theorem iso_of_section {Y T : Scheme.{u}} (f : T ⟶ Y) [ConnectedSpace T]
    [IsFinite f] [Etale f] (r : Y ⟶ T) (hr : r ≫ f = 𝟙 Y) : IsIso f := by
  haveI : IsIso (r ≫ f) := hr ▸ inferInstance
  haveI : IsClosedImmersion r := IsClosedImmersion.of_comp r f
  haveI : Etale r := Etale.of_comp r f
  haveI : Mono r := mono_of_mono_fac hr
  haveI : IsOpenImmersion r := IsOpenImmersion.of_flat_of_mono r
  have hy : Nonempty Y := Nonempty.map f inferInstance
  haveI : Surjective r := ⟨Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨r.isClosedEmbedding.isClosed_range, r.isOpenEmbedding.isOpen_range⟩
      (Set.range_nonempty r))⟩
  haveI : IsIso r := (isIso_iff_isOpenImmersion_and_surjective r).mpr ⟨inferInstance, inferInstance⟩
  exact IsIso.of_isIso_comp_left r f

private theorem finite_etale_surjective {Y T : Scheme.{u}} (f : T ⟶ Y)
    [ConnectedSpace Y] [Nonempty T] [IsFinite f] [Etale f] : Surjective f := by
  exact ⟨Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
      (Set.range_nonempty f))⟩

private theorem eq_generic_closedPoint {Y : Scheme.{u}} [IsIntegral Y]
    (x : Spec Y.functionField) : x = closedPoint Y.functionField := by
  let x' : PrimeSpectrum Y.functionField := x
  change x' = closedPoint Y.functionField
  exact PrimeSpectrum.ext ((Ideal.eq_bot_of_prime x'.asIdeal).trans
    (Ideal.eq_bot_of_prime (closedPoint Y.functionField).asIdeal).symm)

private theorem generic_preimage {Y : Scheme.{u}} [IsIntegral Y] (U : Y.Opens)
    (hU : genericPoint Y ∈ U) :
    (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x hx
  have he : x = closedPoint Y.functionField := eq_generic_closedPoint x
  change Y.fromSpecStalk (genericPoint Y) x ∈ U
  rwa [he, Scheme.fromSpecStalk_closedPoint]

private theorem generic_normalization_iso {Y : Scheme.{u}} [IsIntegral Y]
    {ι : Type v} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (he : ∀ i, Nonempty (U i)) (hcover : iSup U = ⊤)
    (hn : ∀ i, IsIntegrallyClosed Γ(Y, U i)) :
    IsIso (Y.fromSpecStalk (genericPoint Y)).fromNormalization := by
  let j := Y.fromSpecStalk (genericPoint Y)
  haveI : IsAffineHom j := by
    constructor
    intro V hV
    by_cases h : genericPoint Y ∈ V
    · rw [generic_preimage V h]
      exact isAffineOpen_top _
    · have heq : j ⁻¹ᵁ V = ⊥ := by
        apply bot_unique
        intro x hx
        have ex : x = closedPoint Y.functionField := eq_generic_closedPoint x
        change j x ∈ V at hx
        rw [ex, Scheme.fromSpecStalk_closedPoint] at hx
        exact (h hx).elim
      rw [heq]
      exact isAffineOpen_bot _
  change IsIso j.fromNormalization
  change MorphismProperty.isomorphisms Scheme j.fromNormalization
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms _) _ hcover]
  intro i
  let V := U i
  letI : Nonempty V := he i
  letI : IsIntegrallyClosed Γ(Y, V) := hn i
  have hv : genericPoint Y ∈ V :=
    ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using he i)
  change IsIso (j.fromNormalization ∣_ V)
  apply (isIso_morphismRestrict_iff_isIso_app _ (hU i)).mpr
  rw [j.fromNormalization_app (hU i)]
  letI : Algebra Γ(Y, V) Γ(Spec Y.functionField, j ⁻¹ᵁ V) := (j.app V).hom.toAlgebra
  let e : CommRingCat.of Y.functionField ≅ Γ(Spec Y.functionField, j ⁻¹ᵁ V) :=
    (Scheme.ΓSpecIso _).symm ≪≫ (Spec Y.functionField).presheaf.mapIso
      (eqToIso (generic_preimage V hv)).op
  let E : Y.functionField ≃ₐ[Γ(Y, V)] Γ(Spec Y.functionField, j ⁻¹ᵁ V) :=
    { __ := (RingEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom))
      commutes' := fun r => by
        change (Y.presheaf.germ V (genericPoint Y) hv ≫ e.hom) r = j.app V r
        rw [Scheme.fromSpecStalk_app hv]
        rfl }
  haveI : IsFractionRing Γ(Y, V) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y V (hU i)
  haveI : IsFractionRing Γ(Y, V) Γ(Spec Y.functionField, j ⁻¹ᵁ V) := IsFractionRing.of_algEquiv E
  have hb : Function.Bijective (algebraMap Γ(Y, V)
      (integralClosure Γ(Y, V) Γ(Spec Y.functionField, j ⁻¹ᵁ V))) := by
    constructor
    · intro a b hab
      exact IsFractionRing.injective Γ(Y, V) Γ(Spec Y.functionField, j ⁻¹ᵁ V)
        (congrArg Subtype.val hab)
    · intro x
      obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff _).mp (hn i) x.property
      exact ⟨r, Subtype.ext hr⟩
  haveI : IsIso (CommRingCat.ofHom (algebraMap Γ(Y, V)
      (integralClosure Γ(Y, V) Γ(Spec Y.functionField, j ⁻¹ᵁ V)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  infer_instance

private theorem iso_of_open_section {Y T : Scheme.{u}} [IsIntegral Y]
    {ι : Type v} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (he : ∀ i, Nonempty (U i)) (hcover : iSup U = ⊤)
    (hn : ∀ i, IsIntegrallyClosed Γ(Y, U i))
    (f : T ⟶ Y) [ConnectedSpace T] [IsFinite f] [Etale f]
    (V : Y.Opens) [Nonempty V] (r : V.toScheme ⟶ T) (hr : r ≫ f = V.ι) : IsIso f := by
  let j := Y.fromSpecStalk (genericPoint Y)
  haveI : IsIso j.fromNormalization := generic_normalization_iso U hU he hcover hn
  have hv : genericPoint Y ∈ V :=
    ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  let m := V.fromSpecStalkOfMem (genericPoint Y) hv ≫ r
  have h : j = m ≫ f := by simp [m, hr, j]
  apply iso_of_section f (inv j.fromNormalization ≫ j.normalizationDesc m f h)
  simp [j.normalizationDesc_comp]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

private theorem affine_plane_lift {Y T : Scheme.{u}} (f : T ⟶ Y)
    [IsFinite f] [Etale f] [Surjective f]
    (i : Spec (CommRingCat.of (MvPolynomial (Fin 2) (ULift.{u} ℂ))) ⟶ Y) :
    ∃ r : Spec (CommRingCat.of (MvPolynomial (Fin 2) (ULift.{u} ℂ))) ⟶ T, r ≫ f = i := by
  let R := CommRingCat.of (MvPolynomial (Fin 2) (ULift.{u} ℂ))
  let P := pullback f i
  let g : P ⟶ Spec R := pullback.snd f i
  haveI : IsFinite g := inferInstanceAs (IsFinite (pullback.snd f i))
  haveI : Etale g := inferInstanceAs (Etale (pullback.snd f i))
  haveI : Surjective g := inferInstanceAs (Surjective (pullback.snd f i))
  haveI : IsAffine P := isAffine_of_isAffineHom g
  let B := Γ(P, ⊤)
  haveI : Nonempty P := g.surjective.nonempty
  haveI : Nonempty (Spec B) := Nonempty.map P.isoSpec.hom inferInstance
  haveI : Nontrivial B := by
    by_contra hh
    exact (PrimeSpectrum.isEmpty_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp hh)).false (Classical.choice ‹Nonempty (Spec B)›)
  let a : R ⟶ B := (Scheme.ΓSpecIso R).inv ≫ g.appTop
  have hg : P.isoSpec.hom ≫ Spec.map a = g := by
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc]
    change g ≫ (Spec R).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso R).inv = g
    rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hgi : P.isoSpec.inv ≫ g = Spec.map a := by rw [← hg]; simp
  have hf : IsFinite (Spec.map a) := hgi ▸ inferInstance
  have ht : Etale (Spec.map a) := hgi ▸ inferInstance
  let e : Plane ≃+* R := MvPolynomial.mapEquiv (Fin 2) ULift.ringEquiv.symm
  let a' := a.hom.comp e.toRingHom
  letI : Algebra Plane B := a'.toAlgebra
  haveI : Module.Finite Plane B := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff a).mp hf |>.comp (RingHom.Finite.of_surjective _ e.surjective))
  haveI : Algebra.Etale Plane B := by
    letI : Algebra Plane R := e.toRingHom.toAlgebra
    letI : Algebra R B := a.hom.toAlgebra
    letI : IsScalarTower Plane R B := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.Etale Plane R :=
      RingHom.etale_algebraMap.mp (RingHom.Etale.of_bijective (f := e.toRingHom) e.bijective)
    haveI : Algebra.Etale R B :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := a)).mp ht)
    exact Algebra.Etale.comp Plane R B
  obtain ⟨r⟩ := affine_plane_retract (B := B)
  let b : B ⟶ R := CommRingCat.ofHom (e.toRingHom.comp r.toRingHom)
  have hab : a ≫ b = 𝟙 R := by
    apply ConcreteCategory.hom_ext
    intro x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
    change e (r (a x)) = x
    have hx := r.commutes (e.symm x)
    change r (a (e (e.symm x))) = e.symm x at hx
    rw [e.apply_symm_apply] at hx
    rw [hx, e.apply_symm_apply]
  refine ⟨(Spec.map b ≫ P.isoSpec.inv) ≫ pullback.fst f i, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (Spec.map b ≫ P.isoSpec.inv) ≫ g ≫ i = i
  calc
    (Spec.map b ≫ P.isoSpec.inv) ≫ g ≫ i = (Spec.map b ≫ (P.isoSpec.inv ≫ g)) ≫ i := by
      simp only [Category.assoc]
    _ = i := by rw [hgi, ← Spec.map_comp, hab, Spec.map_id, Category.id_comp]

private theorem simply_connected_of_plane_chart {Y : Scheme.{u}} [IsIntegral Y]
    {ι : Type v} (U : ι → Y.Opens) (hU : ∀ j, IsAffineOpen (U j))
    (he : ∀ j, Nonempty (U j)) (hcover : iSup U = ⊤)
    (hn : ∀ j, IsIntegrallyClosed Γ(Y, U j))
    (i : Spec (CommRingCat.of (MvPolynomial (Fin 2) (ULift.{u} ℂ))) ⟶ Y)
    [IsOpenImmersion i] : OMA.S_mo_481251.EtaleSimplyConnected Y := by
  intro T f hconn hfinite hetale
  haveI : Surjective f := finite_etale_surjective f
  obtain ⟨r, hr⟩ := affine_plane_lift f i
  let V := i.opensRange
  haveI : Nonempty V := ⟨⟨i (Classical.choice inferInstance), ⟨_, rfl⟩⟩⟩
  let e := IsOpenImmersion.isoOfRangeEq i V.ι (by simp [V])
  apply iso_of_open_section U hU he hcover hn f V (e.inv ≫ r)
  simp [hr, e]

section ConeAlgebra

open MvPolynomial
open scoped BigOperators

section ConeRing

variable (k : Type u) [Field k] [CharZero k]

private abbrev ConePlane := MvPolynomial (Fin 2) k

private noncomputable def negateVariables : ConePlane k →ₐ[k] ConePlane k :=
  MvPolynomial.aeval fun i => -MvPolynomial.X i

private theorem negateVariables_sq :
    (negateVariables k).comp (negateVariables k) = AlgHom.id k (ConePlane k) := by
  ext i
  simp [negateVariables]

private noncomputable def coneSign : ConePlane k ≃ₐ[k] ConePlane k :=
  AlgEquiv.ofAlgHom (negateVariables k) (negateVariables k) (negateVariables_sq k)
    (negateVariables_sq k)

private theorem coneSign_X (i : Fin 2) : coneSign k (MvPolynomial.X i) = -MvPolynomial.X i := by
  simp [coneSign, negateVariables]

private theorem coneSign_sq : (coneSign k) ^ 2 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  rw [pow_two]
  change coneSign k (coneSign k (MvPolynomial.X i)) = MvPolynomial.X i
  simp [coneSign_X]

private theorem coneGroupFinite : Finite (Subgroup.zpowers (coneSign k)) := by
  have h : IsOfFinOrder (coneSign k) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, by decide, coneSign_sq k⟩
  exact h.finite_zpowers.to_subtype


private noncomputable abbrev Cone := OMA.S_mo_481251.invariantSubalgebra
  (Subgroup.zpowers (coneSign k)).subtype

private theorem cone_mem (p : ConePlane k) :
    p ∈ Cone k ↔ coneSign k p = p := by
  refine ⟨fun h => h ⟨coneSign k, Subgroup.mem_zpowers _⟩, fun h g => ?_⟩
  letI : MulAction (ConePlane k ≃ₐ[k] ConePlane k) (ConePlane k) := {
    smul f p := f p
    one_smul _ := rfl
    mul_smul _ _ _ := rfl }
  exact smul_eq_self_of_mem_zpowers g.property h

private noncomputable def coneS : Cone k :=
  ⟨MvPolynomial.X 0 ^ 2, (cone_mem k _).mpr (by simp [coneSign_X, neg_sq])⟩

private noncomputable def coneT : Cone k :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 1, (cone_mem k _).mpr (by simp [coneSign_X])⟩

private noncomputable def coneU : Cone k :=
  ⟨MvPolynomial.X 1 ^ 2, (cone_mem k _).mpr (by simp [coneSign_X, neg_sq])⟩

private theorem cone_relation : coneS k * coneU k = coneT k ^ 2 := by
  apply Subtype.ext
  change MvPolynomial.X (R := k) 0 ^ 2 * MvPolynomial.X 1 ^ 2 = (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2
  rw [mul_pow]

private theorem monomial_fin_two (n : Fin 2 →₀ ℕ) (c : k) :
    MvPolynomial.monomial n c = MvPolynomial.C c * MvPolynomial.X 0 ^ n 0 * MvPolynomial.X 1 ^ n 1 := by
  have hn : Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1) = n := by
    ext i
    fin_cases i <;> simp
  rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, hn, MvPolynomial.C_mul_monomial,
    mul_one]

private theorem coneSign_monomial (n : Fin 2 →₀ ℕ) (c : k) :
    coneSign k (MvPolynomial.monomial n c) = MvPolynomial.monomial n (c * (-1) ^ (n 0 + n 1)) := by
  rw [monomial_fin_two k n c, monomial_fin_two k n (c * (-1) ^ (n 0 + n 1))]
  let f := (coneSign k).toAlgHom
  change f (MvPolynomial.C c * MvPolynomial.X 0 ^ n 0 * MvPolynomial.X 1 ^ n 1) = _
  have hx (i : Fin 2) : f (MvPolynomial.X i) = -MvPolynomial.X i := coneSign_X k i
  have hc : f (MvPolynomial.C c) = MvPolynomial.C c := f.commutes c
  rw [map_mul, map_mul, map_pow, map_pow, hc, hx, hx]
  simp only [← neg_one_mul (MvPolynomial.X (R := k) _), mul_pow, ← MvPolynomial.C_neg, ← MvPolynomial.C_1, ← map_pow, pow_add, map_mul]
  ring

private theorem cone_coeff_even {p : ConePlane k} (hp : p ∈ Cone k)
    {n : Fin 2 →₀ ℕ} (hn : n ∈ p.support) : Even (n 0 + n 1) := by
  classical
  have hh := congrArg (MvPolynomial.coeff n) ((cone_mem k p).mp hp)
  conv_lhs at hh => rw [p.as_sum]
  simp only [map_sum, coneSign_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hh
  rw [Finset.sum_ite_eq' _ _ _, if_pos hn] at hh
  have hc := mem_support_iff.mp hn
  have he := (mul_left_cancel₀ hc (hh.trans (mul_one _).symm))
  rcases Nat.even_or_odd (n 0 + n 1) with he' | ho
  · exact he'
  · have hneg : (-1 : k) = 1 := (ho.neg_one_pow).symm.trans he
    have : (2 : k) = 0 := by linear_combination -hneg
    norm_num at this

set_option maxHeartbeats 1500000 in
private theorem cone_generators :
    Algebra.adjoin k ({coneS k, coneT k, coneU k} : Set (Cone k)) = ⊤ := by
  classical
  let D := Algebra.adjoin k ({coneS k, coneT k, coneU k} : Set (Cone k))
  have hs : coneS k ∈ D := Algebra.subset_adjoin (by simp)
  have ht : coneT k ∈ D := Algebra.subset_adjoin (by simp)
  have hu : coneU k ∈ D := Algebra.subset_adjoin (by simp)
  apply top_unique
  intro p _
  have hp (n : Fin 2 →₀ ℕ) (hn : n ∈ (p : ConePlane k).support) :
      ∃ a ∈ D, (a : ConePlane k) = MvPolynomial.monomial n (MvPolynomial.coeff n p) := by
    have h := cone_coeff_even k p.property hn
    obtain ⟨m, hm⟩ := h
    let e := n 0 % 2
    have h0 : n 0 = 2 * (n 0 / 2) + e := by dsimp [e]; omega
    have h1 : n 1 = 2 * (n 1 / 2) + e := by dsimp [e]; omega
    refine ⟨algebraMap k (Cone k) (MvPolynomial.coeff n p) *
      coneS k ^ (n 0 / 2) * coneU k ^ (n 1 / 2) * coneT k ^ e,
      D.mul_mem (D.mul_mem (D.mul_mem (D.algebraMap_mem _) (D.pow_mem hs _))
        (D.pow_mem hu _)) (D.pow_mem ht _), ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
      MvPolynomial.algebraMap_eq, coneS, coneT, coneU]
    rw [monomial_fin_two, ← pow_mul, ← pow_mul, mul_pow]
    conv_rhs => rw [h0, h1, pow_add, pow_add]
    ring
  choose a ha hae using hp
  have heq : (∑ n ∈ (p : ConePlane k).support.attach, a n n.property) = p := by
    apply Subtype.ext
    change (Cone k).val (∑ n ∈ (p : ConePlane k).support.attach, a n n.property) = (p : ConePlane k)
    rw [map_sum]
    let q : ConePlane k := p
    calc
      _ = ∑ n ∈ q.support.attach, MvPolynomial.monomial n.val (MvPolynomial.coeff n.val q) :=
        Finset.sum_congr rfl (fun n _ => hae n n.property)
      _ = q := (Finset.sum_attach q.support (fun n => MvPolynomial.monomial n (MvPolynomial.coeff n q))).trans
        (as_sum q).symm
  exact heq ▸ D.sum_mem (fun i _ => ha i i.property)


private def evenExponents : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {a | Even (a 0 + a 1)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change Even (a 0 + a 1) at ha
    change Even (b 0 + b 1) at hb
    change Even (a 0 + b 0 + (a 1 + b 1))
    rw [show a 0 + b 0 + (a 1 + b 1) = (a 0 + a 1) + (b 0 + b 1) by omega]
    exact ha.add hb

private noncomputable def evenEmbed :
    AddMonoidAlgebra k evenExponents →ₐ[k] ConePlane k :=
  AddMonoidAlgebra.lift k _ _ {
    toFun a := MvPolynomial.monomial a.toAdd.val 1
    map_one' := rfl
    map_mul' a b := by
      change MvPolynomial.monomial (a.toAdd.val + b.toAdd.val) 1 = _
      rw [MvPolynomial.monomial_mul, one_mul] }

private theorem evenEmbed_apply (a : AddMonoidAlgebra k evenExponents) :
    evenEmbed k a = AddMonoidAlgebra.mapDomain Subtype.val a := by
  induction a using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a c p _ _ ih =>
    rw [map_add, AddMonoidAlgebra.mapDomain_add, ih, AddMonoidAlgebra.mapDomain_single]
    rw [evenEmbed, AddMonoidAlgebra.lift_single]
    congr 1
    change c • MvPolynomial.monomial a.val (1 : k) = _
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rfl

private theorem evenEmbed_injective : Function.Injective (evenEmbed k) := by
  intro a b h
  rw [evenEmbed_apply, evenEmbed_apply] at h
  exact AddMonoidAlgebra.mapDomain_injective Subtype.val_injective h

private theorem evenEmbed_range : (evenEmbed k).range = Cone k := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    induction a using AddMonoidAlgebra.induction with
    | zero => simpa using (Cone k).zero_mem
    | single_add a c p _ _ ih =>
      rw [map_add]
      refine (Cone k).add_mem ?_ ih
      change evenEmbed k (AddMonoidAlgebra.single a c) ∈ Cone k
      rw [evenEmbed_apply, AddMonoidAlgebra.mapDomain_single]
      exact (cone_mem k _).mpr (by
        change coneSign k (MvPolynomial.monomial a.val c) = MvPolynomial.monomial a.val c
        rw [coneSign_monomial, a.property.neg_one_pow, mul_one])
  · intro hp
    classical
    let a (n : p.support) : evenExponents := ⟨n, cone_coeff_even k hp n.property⟩
    refine ⟨∑ n ∈ p.support.attach, AddMonoidAlgebra.single (a n) (MvPolynomial.coeff n p), ?_⟩
    change evenEmbed k (∑ n ∈ p.support.attach, AddMonoidAlgebra.single (a n) (MvPolynomial.coeff n p)) = p
    rw [map_sum]
    simp_rw [evenEmbed_apply, AddMonoidAlgebra.mapDomain_single]
    change (∑ n ∈ p.support.attach, MvPolynomial.monomial n.val (MvPolynomial.coeff n p)) = p
    exact (Finset.sum_attach _ (fun n => MvPolynomial.monomial n (MvPolynomial.coeff n p))).trans (as_sum _).symm

private noncomputable def evenEquiv : AddMonoidAlgebra k evenExponents ≃ₐ[k] Cone k :=
  (AlgEquiv.ofInjective (evenEmbed k) (evenEmbed_injective k)).trans
    (Subalgebra.equivOfEq _ _ (evenEmbed_range k))

private noncomputable def evenMonoidMap {B : Type u} [CommRing B]
    (s t u : B) (h : s * u = t ^ 2) : Multiplicative evenExponents →* B where
  toFun a := s ^ (a.toAdd.val 0 / 2) * u ^ (a.toAdd.val 1 / 2) * t ^ (a.toAdd.val 0 % 2)
  map_one' := by change s ^ (0 / 2) * u ^ (0 / 2) * t ^ (0 % 2) = 1; simp
  map_mul' a b := by
    let x := a.toAdd.val 0
    let y := a.toAdd.val 1
    let x' := b.toAdd.val 0
    let y' := b.toAdd.val 1
    have ha : Even (x + y) := a.toAdd.property
    have hb : Even (x' + y') := b.toAdd.property
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := hb
    change s ^ ((x + x') / 2) * u ^ ((y + y') / 2) * t ^ ((x + x') % 2) =
      (s ^ (x / 2) * u ^ (y / 2) * t ^ (x % 2)) *
        (s ^ (x' / 2) * u ^ (y' / 2) * t ^ (x' % 2))
    by_cases hx : x % 2 = 0
    · have hx1 : (x + x') / 2 = x / 2 + x' / 2 := by omega
      have hy1 : (y + y') / 2 = y / 2 + y' / 2 := by omega
      have ht : (x + x') % 2 = x' % 2 := by omega
      rw [hx1, hy1, ht, hx, pow_zero, mul_one, pow_add, pow_add]
      ring
    · by_cases hx' : x' % 2 = 0
      · have hx1 : (x + x') / 2 = x / 2 + x' / 2 := by omega
        have hy1 : (y + y') / 2 = y / 2 + y' / 2 := by omega
        have ht : (x + x') % 2 = x % 2 := by omega
        rw [hx1, hy1, ht, hx', pow_zero, mul_one, pow_add, pow_add]
        ring
      · have hx1 : (x + x') / 2 = x / 2 + x' / 2 + 1 := by omega
        have hy1 : (y + y') / 2 = y / 2 + y' / 2 + 1 := by omega
        have ht : (x + x') % 2 = 0 := by omega
        rw [hx1, hy1, ht, show x % 2 = 1 by omega, show x' % 2 = 1 by omega,
          pow_zero, mul_one, pow_add, pow_add, pow_add, pow_add, pow_one, pow_one, pow_one]
        linear_combination (s ^ (x / 2) * u ^ (y / 2) * s ^ (x' / 2) * u ^ (y' / 2)) * h

private noncomputable def coneLift {B : Type u} [CommRing B] [Algebra k B]
    (s t u : B) (h : s * u = t ^ 2) : Cone k →ₐ[k] B :=
  (AddMonoidAlgebra.lift k B evenExponents (evenMonoidMap s t u h)).comp
    (evenEquiv k).symm.toAlgHom

private theorem evenEquiv_single (a : evenExponents) :
    ((evenEquiv k (AddMonoidAlgebra.single a 1) : Cone k) : ConePlane k) =
      MvPolynomial.monomial a.val 1 := by
  change evenEmbed k (AddMonoidAlgebra.single a 1) = _
  rw [evenEmbed_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem coneLift_S {B : Type u} [CommRing B] [Algebra k B]
    (s t u : B) (h : s * u = t ^ 2) : coneLift k s t u h (coneS k) = s := by
  let a : evenExponents := ⟨Finsupp.single 0 2, by
    change Even ((Finsupp.single (0 : Fin 2) 2) 0 + (Finsupp.single (0 : Fin 2) 2) 1)
    norm_num [Finsupp.single_apply, Finsupp.add_apply]⟩
  have he : evenEquiv k (AddMonoidAlgebra.single a 1) = coneS k := by
    apply Subtype.ext
    rw [evenEquiv_single]
    exact MvPolynomial.X_pow_eq_monomial.symm
  rw [← he]
  simp [coneLift, evenMonoidMap, a]

private theorem coneLift_T {B : Type u} [CommRing B] [Algebra k B]
    (s t u : B) (h : s * u = t ^ 2) : coneLift k s t u h (coneT k) = t := by
  let a : evenExponents := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
    change Even (((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) : Fin 2 →₀ ℕ) 0 +
      ((Finsupp.single 0 1 + Finsupp.single 1 1) : Fin 2 →₀ ℕ) 1)
    norm_num [Finsupp.single_apply, Finsupp.add_apply]⟩
  have he : evenEquiv k (AddMonoidAlgebra.single a 1) = coneT k := by
    apply Subtype.ext
    rw [evenEquiv_single]
    change MvPolynomial.monomial _ 1 = MvPolynomial.X 0 * MvPolynomial.X 1
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [← he]
  simp [coneLift, evenMonoidMap, a]

private theorem coneLift_U {B : Type u} [CommRing B] [Algebra k B]
    (s t u : B) (h : s * u = t ^ 2) : coneLift k s t u h (coneU k) = u := by
  let a : evenExponents := ⟨Finsupp.single 1 2, by
    change Even ((Finsupp.single (1 : Fin 2) 2) 0 + (Finsupp.single (1 : Fin 2) 2) 1)
    norm_num [Finsupp.single_apply, Finsupp.add_apply]⟩
  have he : evenEquiv k (AddMonoidAlgebra.single a 1) = coneU k := by
    apply Subtype.ext
    rw [evenEquiv_single]
    exact MvPolynomial.X_pow_eq_monomial.symm
  rw [← he]
  simp [coneLift, evenMonoidMap, a]

private theorem cone_ext {B : Type u} [CommRing B] [Algebra k B] {f g : Cone k →ₐ[k] B}
    (hs : f (coneS k) = g (coneS k)) (ht : f (coneT k) = g (coneT k))
    (hu : f (coneU k) = g (coneU k)) : f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (cone_generators k)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

end ConeRing

open CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

section ConeCharts

variable (k : Type u) [Field k] [CharZero k]

private noncomputable abbrev coneBase : ConePlane k := MvPolynomial.X 0
private noncomputable abbrev coneFiber : ConePlane k := MvPolynomial.X 1
private noncomputable abbrev ConeOverlap := Localization.Away (coneFiber k)
private noncomputable abbrev ConeAway := Localization.Away (coneS k)

private noncomputable abbrev overlapMap := algebraMap (ConePlane k) (ConeOverlap k)
private noncomputable abbrev awayMap := algebraMap (Cone k) (ConeAway k)
private noncomputable abbrev zInv : ConeOverlap k := IsLocalization.Away.invSelf (coneFiber k)
private noncomputable abbrev sInv : ConeAway k := IsLocalization.Away.invSelf (coneS k)

private theorem z_inv : overlapMap k (coneFiber k) * zInv k = 1 :=
  IsLocalization.Away.mul_invSelf _
private theorem s_inv : awayMap k (coneS k) * sInv k = 1 :=
  IsLocalization.Away.mul_invSelf _

private noncomputable def coneToOverlap : Cone k →ₐ[k] ConeOverlap k :=
  coneLift k (zInv k) (overlapMap k (coneBase k) * zInv k)
    (overlapMap k (coneBase k) ^ 2 * zInv k) (by ring)

private noncomputable def planeToAway : ConePlane k →ₐ[k] ConeAway k :=
  MvPolynomial.aeval ![awayMap k (coneT k) * sInv k, sInv k]

private theorem planeToAway_base :
    planeToAway k (coneBase k) = awayMap k (coneT k) * sInv k := by simp [planeToAway]
private theorem planeToAway_fiber :
    planeToAway k (coneFiber k) = sInv k := by simp [planeToAway]

private theorem coneToOverlap_unit : IsUnit (coneToOverlap k (coneS k)) := by
  rw [show coneToOverlap k (coneS k) = zInv k from coneLift_S ..]
  exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm, z_inv]⟩

private theorem planeToAway_unit : IsUnit (planeToAway k (coneFiber k)) := by
  rw [planeToAway_fiber]
  exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm, s_inv]⟩

private noncomputable def awayToOverlap : ConeAway k →ₐ[k] ConeOverlap k :=
  IsLocalization.Away.liftAlgHom (coneS k) (coneToOverlap_unit k)

private noncomputable def overlapToAway : ConeOverlap k →ₐ[k] ConeAway k :=
  IsLocalization.Away.liftAlgHom (coneFiber k) (planeToAway_unit k)

private theorem awayToOverlap_map (x : Cone k) :
    awayToOverlap k (awayMap k x) = coneToOverlap k x :=
  IsLocalization.Away.lift_eq (coneS k) (coneToOverlap_unit k) x

private theorem overlapToAway_map (x : ConePlane k) :
    overlapToAway k (overlapMap k x) = planeToAway k x :=
  IsLocalization.Away.lift_eq (coneFiber k) (planeToAway_unit k) x

private theorem commRing_inverse_unique {A : Type*} [CommRing A] {a b c : A}
    (hab : a * b = 1) (hac : a * c = 1) : b = c := by
  calc
    b = b * (a * c) := by rw [hac, mul_one]
    _ = (a * b) * c := by ring
    _ = c := by rw [hab, one_mul]

private theorem overlapToAway_inv : overlapToAway k (zInv k) = awayMap k (coneS k) := by
  have h := congrArg (overlapToAway k) (z_inv k)
  simp only [map_mul, map_one, overlapToAway_map, planeToAway_fiber] at h
  exact commRing_inverse_unique h (by rw [mul_comm, s_inv])

private theorem awayToOverlap_inv : awayToOverlap k (sInv k) = overlapMap k (coneFiber k) := by
  have h := congrArg (awayToOverlap k) (s_inv k)
  simp only [map_mul, map_one, awayToOverlap_map, coneToOverlap, coneLift_S] at h
  exact commRing_inverse_unique h (by rw [mul_comm, z_inv])

private theorem overlap_away_inverse :
    (awayToOverlap k).comp (overlapToAway k) = AlgHom.id k (ConeOverlap k) := by
  ext x : 1
  apply MvPolynomial.algHom_ext
  intro i
  change awayToOverlap k (overlapToAway k (overlapMap k (MvPolynomial.X i))) = overlapMap k (MvPolynomial.X i)
  rw [overlapToAway_map]
  fin_cases i
  · change awayToOverlap k (planeToAway k (coneBase k)) = overlapMap k (coneBase k)
    rw [planeToAway_base, map_mul, awayToOverlap_map, awayToOverlap_inv]
    rw [coneToOverlap, coneLift_T]
    rw [mul_assoc, mul_comm (zInv k), z_inv, mul_one]
  · change awayToOverlap k (planeToAway k (coneFiber k)) = overlapMap k (coneFiber k)
    rw [planeToAway_fiber, awayToOverlap_inv]

private theorem away_overlap_inverse :
    (overlapToAway k).comp (awayToOverlap k) = AlgHom.id k (ConeAway k) := by
  ext x : 1
  have he (x : Cone k) :
      overlapToAway k (awayToOverlap k (awayMap k x)) =
        overlapToAway k (coneToOverlap k x) := by rw [awayToOverlap_map]
  apply cone_ext k
  · change overlapToAway k (awayToOverlap k (awayMap k (coneS k))) = awayMap k (coneS k)
    rw [he, coneToOverlap, coneLift_S, overlapToAway_inv]
  · change overlapToAway k (awayToOverlap k (awayMap k (coneT k))) = awayMap k (coneT k)
    rw [he, coneToOverlap, coneLift_T, map_mul, overlapToAway_map, planeToAway_base,
      overlapToAway_inv, mul_assoc, mul_comm (sInv k), s_inv, mul_one]
  · change overlapToAway k (awayToOverlap k (awayMap k (coneU k))) = awayMap k (coneU k)
    rw [he, coneToOverlap, coneLift_U, map_mul, map_pow, overlapToAway_map,
      planeToAway_base, overlapToAway_inv]
    have hh := congrArg (awayMap k) (cone_relation k)
    simp only [map_mul, map_pow] at hh
    calc
      _ = awayMap k (coneU k) * (awayMap k (coneS k) * sInv k) ^ 2 := by
        rw [mul_pow, ← hh]
        ring
      _ = _ := by rw [s_inv, one_pow, mul_one]

private noncomputable def awayOverlapEquiv : ConeAway k ≃ₐ[k] ConeOverlap k :=
  AlgEquiv.ofAlgHom (awayToOverlap k) (overlapToAway k) (overlap_away_inverse k)
    (away_overlap_inverse k)

private noncomputable def coneSwapHom : Cone k →ₐ[k] Cone k :=
  coneLift k (coneU k) (coneT k) (coneS k) (by rw [mul_comm, cone_relation])

private theorem coneSwapHom_sq : (coneSwapHom k).comp (coneSwapHom k) = AlgHom.id _ _ := by
  apply cone_ext k <;> simp [coneSwapHom, coneLift_S, coneLift_T, coneLift_U]

private noncomputable def coneSwap : Cone k ≃ₐ[k] Cone k :=
  AlgEquiv.ofAlgHom (coneSwapHom k) (coneSwapHom k) (coneSwapHom_sq k) (coneSwapHom_sq k)

end ConeCharts

end ConeAlgebra

section ConeVertex

open Polynomial

variable (k : Type u) [Field k] [CharZero k]

private noncomputable def coneAug : Cone k →ₐ[k] k :=
  coneLift k 0 0 0 (by simp)

private noncomputable def coneVertex : PrimeSpectrum (Cone k) where
  asIdeal := RingHom.ker (coneAug k)
  isPrime := RingHom.ker_isPrime (coneAug k)

private theorem coneVertex_maximal : (coneVertex k).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (coneAug k)
    (fun c => ⟨algebraMap k (Cone k) c, by simp⟩)

private theorem eq_vertex_of_mem {q : PrimeSpectrum (Cone k)}
    (hs : coneS k ∈ q.asIdeal) (hu : coneU k ∈ q.asIdeal) : q = coneVertex k := by
  have ht : coneT k ∈ q.asIdeal := q.isPrime.mem_of_pow_mem 2
    ((cone_relation k) ▸ q.asIdeal.mul_mem_right _ hs)
  let f := Ideal.Quotient.mkₐ k q.asIdeal
  have h : f = (Algebra.ofId k (Cone k ⧸ q.asIdeal)).comp (coneAug k) := by
    refine @cone_ext k _ _ (Cone k ⧸ q.asIdeal) _ _ f _ ?_ ?_ ?_
    · change Ideal.Quotient.mk q.asIdeal (coneS k) = algebraMap k _ (coneAug k (coneS k))
      rw [coneAug, coneLift_S, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
    · change Ideal.Quotient.mk q.asIdeal (coneT k) = algebraMap k _ (coneAug k (coneT k))
      rw [coneAug, coneLift_T, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
    · change Ideal.Quotient.mk q.asIdeal (coneU k) = algebraMap k _ (coneAug k (coneU k))
      rw [coneAug, coneLift_U, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
  apply PrimeSpectrum.ext
  exact (Ideal.IsMaximal.eq_of_le (coneVertex_maximal k) q.isPrime.ne_top (by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f a = 0
    rw [h, AlgHom.comp_apply, show coneAug k a = 0 from ha, map_zero])).symm

private noncomputable abbrev cubeIdeal : Ideal k[X] := Ideal.span {(Polynomial.X : k[X]) ^ 3}
private noncomputable abbrev Cube := k[X] ⧸ cubeIdeal k
private noncomputable abbrev eps : Cube k := Ideal.Quotient.mk _ Polynomial.X
private noncomputable abbrev epsIdeal : Ideal (Cube k) := Ideal.span {eps k ^ 2}

private theorem eps_cube : eps k ^ 3 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem eps_sq_ne : eps k ^ 2 ≠ 0 := by
  rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  have h' := Polynomial.natDegree_le_of_dvd h (pow_ne_zero 2 Polynomial.X_ne_zero)
  simpa using h'

private theorem epsIdeal_nil : IsNilpotent (epsIdeal k) := by
  refine ⟨2, ?_⟩
  change epsIdeal k ^ 2 = ⊥
  rw [epsIdeal, Ideal.span_singleton_pow, ← pow_mul, show 2 * 2 = 3 + 1 by decide,
    pow_succ, eps_cube, zero_mul, Ideal.span_singleton_zero]

private noncomputable def cubeAug : Cube k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (cubeIdeal k) (Polynomial.aeval (0 : k)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp)

private theorem cubeAug_eps : cubeAug k (eps k) = 0 := by
  change Polynomial.aeval (0 : k) Polynomial.X = 0
  simp

private noncomputable def squareAug : (Cube k ⧸ epsIdeal k) →ₐ[k] k :=
  Ideal.Quotient.liftₐ (epsIdeal k) (cubeAug k) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [cubeAug_eps])

private theorem square_unit (a : Cube k ⧸ epsIdeal k) (ha : squareAug k a ≠ 0) :
    IsUnit a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (epsIdeal k) a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (cubeIdeal k) b
  let f := (Ideal.Quotient.mkₐ k (epsIdeal k)).comp (Ideal.Quotient.mkₐ k (cubeIdeal k))
  change IsUnit (f p)
  change Polynomial.aeval (0 : k) p ≠ 0 at ha
  have hc : p.coeff 0 ≠ 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using ha
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  rw [sub_eq_iff_eq_add] at hq
  rw [hq, map_add, map_mul]
  refine IsNilpotent.isUnit_add_right_of_commute ?_ ?_
    (Commute.all (f Polynomial.X * f q) (f (Polynomial.C (p.coeff 0))))
  · have hx : f Polynomial.X ^ 3 = 0 := by
      change (Ideal.Quotient.mkₐ k (epsIdeal k) (eps k)) ^ 3 = 0
      rw [← map_pow, eps_cube, map_zero]
    refine ⟨3, ?_⟩
    calc
      _ = f Polynomial.X ^ 3 * f q ^ 3 := mul_pow (f Polynomial.X) (f q) 3
      _ = 0 := by
        rw [hx]
        exact zero_mul (f q ^ 3)
  · change IsUnit (f (algebraMap k k[X] (p.coeff 0)))
    rw [AlgHom.commutes]
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap k _)

private noncomputable def vertexTest : Cone k →ₐ[k] (Cube k ⧸ epsIdeal k) :=
  coneLift k 0 (Ideal.Quotient.mk _ (eps k)) 0 (by
    change (0 : Cube k ⧸ epsIdeal k) = _
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))).symm)

private theorem squareAug_test : (squareAug k).comp (vertexTest k) = coneAug k := by
  apply cone_ext k
  · simp [vertexTest, coneAug, coneLift_S]
  · simp only [AlgHom.comp_apply, vertexTest, coneAug, coneLift_T]
    change cubeAug k (eps k) = 0
    exact cubeAug_eps k
  · simp [vertexTest, coneAug, coneLift_U]

private theorem coneVertex_not_formallySmooth :
    ¬ Algebra.FormallySmooth k (Localization.AtPrime (coneVertex k).asIdeal) := by
  intro h
  let L := Localization.AtPrime (coneVertex k).asIdeal
  letI : Algebra.FormallySmooth k L := h
  have hu (a : (coneVertex k).asIdeal.primeCompl) : IsUnit (vertexTest k a) :=
    square_unit k _ (by rw [← AlgHom.comp_apply, squareAug_test]; exact a.property)
  let test : L →ₐ[k] (Cube k ⧸ epsIdeal k) :=
    IsLocalization.liftAlgHom (A := k) (R := Cone k)
      (M := (coneVertex k).asIdeal.primeCompl) (S := L)
      (P := Cube k ⧸ epsIdeal k) (f := vertexTest k) hu
  obtain ⟨lift, hlift⟩ := Algebra.FormallySmooth.exists_lift (R := k) (A := L) (epsIdeal k) (epsIdeal_nil k) test
  let f := lift.comp (IsScalarTower.toAlgHom k (Cone k) L)
  have hf (a : Cone k) : Ideal.Quotient.mk (epsIdeal k) (f a) = vertexTest k a := by
    calc
      _ = test (algebraMap (Cone k) L a) := DFunLike.congr_fun hlift _
      _ = _ := IsLocalization.lift_eq hu _
  have hs : f (coneS k) ∈ epsIdeal k := Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa only [vertexTest, coneLift_S] using hf (coneS k))
  have hu : f (coneU k) ∈ epsIdeal k := Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa only [vertexTest, coneLift_U] using hf (coneU k))
  have ht : f (coneT k) - eps k ∈ epsIdeal k := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, hf, vertexTest, coneLift_T, sub_self])
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hs
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ht
  rw [sub_eq_iff_eq_add] at hc
  have hrel := congrArg f (cone_relation k)
  simp only [map_mul, map_pow] at hrel
  rw [ha, hb, hc] at hrel
  apply eps_sq_ne k
  linear_combination -hrel + (eps k * a * b - eps k * c ^ 2 - 2 * c) * eps_cube k

end ConeVertex

section ConeNormal

variable (k : Type u) [Field k] [CharZero k]

private theorem cone_normal : IsIntegrallyClosed (Cone k) := by
  let A := Cone k
  let B := ConePlane k
  let K := FractionRing A
  let L := FractionRing B
  let g : A →+* L := (algebraMap B L).comp (algebraMap A B)
  have hg : Function.Injective g :=
    (IsFractionRing.injective B L).comp Subtype.val_injective
  let f : K →+* L := IsFractionRing.lift hg
  have hf (a : A) : f (algebraMap A K a) = algebraMap B L (a : B) :=
    IsFractionRing.lift_algebraMap hg a
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  have hfx : IsIntegral A (f x) := hx.map (show K →ₐ[A] L from
    { f with commutes' := hf })
  have hB : IsIntegrallyClosed B := inferInstance
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff L).mp hB hfx.tower_top
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A x
  have hb0 : algebraMap B L (b : B) ≠ 0 :=
    fun hz => nonZeroDivisors.ne_zero hb (hg (by simpa [g] using hz))
  have hpb : p * (b : B) = (a : B) := by
    apply IsFractionRing.injective B L
    rw [map_mul, hp, ← hab, map_div₀, hf, hf, div_mul_cancel₀ _ hb0]
  have hi := congrArg (coneSign k) hpb
  rw [map_mul, (cone_mem k _).mp b.property, (cone_mem k _).mp a.property, ← hpb] at hi
  have hpinv : coneSign k p = p :=
    mul_right_cancel₀ (fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)) hi
  refine ⟨⟨p, (cone_mem k _).mpr hpinv⟩, f.injective ?_⟩
  rw [hf]
  exact hp

end ConeNormal

section ConeScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

variable (k : Type u) [Field k] [CharZero k]

private noncomputable abbrev affineSpec (R : Type u) [CommRing R] := Spec (CommRingCat.of R)
private noncomputable abbrev algSpec {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) : affineSpec B ⟶ affineSpec A :=
  Spec.map (CommRingCat.ofHom f.toRingHom)

private noncomputable abbrev structureOf (R : Type u) [CommRing R] [Algebra k R] :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

private theorem algSpec_closed {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Surjective f) :
    IsClosedImmersion (algSpec k f) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom f.toRingHom) hf

private theorem algSpec_closed_comp_iso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Surjective f)
    {X : Scheme.{u}} (e : affineSpec A ≅ X) : IsClosedImmersion (algSpec k f ≫ e.hom) := by
  haveI := algSpec_closed k f hf
  exact IsClosedImmersion.comp (algSpec k f) e.hom

private theorem algSpec_structure {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) :
    algSpec k f ≫ structureOf k A = structureOf k B := by
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
    Spec.map (CommRingCat.ofHom (algebraMap k B))
  rw [← Spec.map_comp]
  apply congrArg (fun g => Spec.map g)
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

private noncomputable abbrev planeOverlapHom :
    ConePlane k →ₐ[k] ConeOverlap k := IsScalarTower.toAlgHom _ _ _
private noncomputable abbrev coneAwayHom :
    Cone k →ₐ[k] ConeAway k := IsScalarTower.toAlgHom _ _ _

private noncomputable abbrev toCone := algSpec k (coneToOverlap k)
private noncomputable abbrev toPlane := algSpec k (planeOverlapHom k)

private theorem toCone_factor :
    toCone k = algSpec k (awayOverlapEquiv k).toAlgHom ≫ algSpec k (coneAwayHom k) := by
  rw [← Spec.map_comp]
  apply congrArg (fun g => Spec.map g)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact fun a => (awayToOverlap_map k a).symm

private instance toCone_open : IsOpenImmersion (toCone k) := by
  rw [toCone_factor]
  have : IsIso (algSpec k (awayOverlapEquiv k).toAlgHom) :=
    inferInstanceAs (IsIso (Spec.map (awayOverlapEquiv k).toRingEquiv.toCommRingCatIso.hom))
  have : IsOpenImmersion (algSpec k (coneAwayHom k)) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Cone k)) (coneS k)
  infer_instance

private instance toPlane_open : IsOpenImmersion (toPlane k) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (ConePlane k)) (coneFiber k)

private theorem toCone_range :
    Set.range (toCone k) = (PrimeSpectrum.basicOpen (coneS k) : Set (PrimeSpectrum (Cone k))) := by
  rw [toCone_factor]
  have : IsIso (algSpec k (awayOverlapEquiv k).toAlgHom) :=
    inferInstanceAs (IsIso (Spec.map (awayOverlapEquiv k).toRingEquiv.toCommRingCatIso.hom))
  change Set.range ((algSpec k (coneAwayHom k) : affineSpec (ConeAway k) → affineSpec (Cone k)) ∘
      (algSpec k (awayOverlapEquiv k).toAlgHom : affineSpec (ConeOverlap k) → affineSpec (ConeAway k))) = _
  have hsur : Function.Surjective (algSpec k (awayOverlapEquiv k).toAlgHom) :=
    (Scheme.Hom.homeomorph (algSpec k (awayOverlapEquiv k).toAlgHom)).surjective
  rw [Set.range_comp, hsur.range_eq, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range (ConeAway k) (coneS k)

private noncomputable abbrev toConeOther := toCone k ≫ algSpec k (coneSwap k).toAlgHom

private theorem toConeOther_range :
    Set.range (toConeOther k) =
      (PrimeSpectrum.basicOpen (coneU k) : Set (PrimeSpectrum (Cone k))) := by
  change Set.range ((algSpec k (coneSwap k).toAlgHom : affineSpec (Cone k) → affineSpec (Cone k)) ∘
    (toCone k : affineSpec (ConeOverlap k) → affineSpec (Cone k))) = _
  rw [Set.range_comp, toCone_range]
  ext q
  change (∃ p ∈ PrimeSpectrum.basicOpen (coneS k),
    PrimeSpectrum.comap (coneSwapHom k).toRingHom p = q) ↔ coneU k ∉ q.asIdeal
  have hswap (p : PrimeSpectrum (Cone k)) :
      PrimeSpectrum.comap (coneSwapHom k).toRingHom
        (PrimeSpectrum.comap (coneSwapHom k).toRingHom p) = p := by
    change (PrimeSpectrum.comap (coneSwapHom k).toRingHom ∘
      PrimeSpectrum.comap (coneSwapHom k).toRingHom) p = p
    rw [← PrimeSpectrum.comap_comp]
    change PrimeSpectrum.comap ((coneSwapHom k).comp (coneSwapHom k)).toRingHom p = p
    rw [coneSwapHom_sq]
    rfl
  constructor
  · rintro ⟨p, hp, rfl⟩
    change coneSwapHom k (coneU k) ∉ p.asIdeal
    rw [coneSwapHom, coneLift_U]
    exact hp
  · intro h
    refine ⟨PrimeSpectrum.comap (coneSwapHom k).toRingHom q, ?_, hswap q⟩
    change coneSwapHom k (coneS k) ∉ q.asIdeal
    rwa [coneSwapHom, coneLift_S]

private theorem structure_plane_smooth : Smooth (structureOf k (ConePlane k)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩)

private theorem structure_overlap_smooth : Smooth (structureOf k (ConeOverlap k)) := by
  have : Algebra.FinitePresentation (ConePlane k) (ConeOverlap k) :=
    IsLocalization.Away.finitePresentation (coneFiber k)
  have : Algebra.FinitePresentation k (ConeOverlap k) :=
    Algebra.FinitePresentation.trans _ (ConePlane k) _
  have : Algebra.Smooth k (ConeOverlap k) := ⟨inferInstance, inferInstance⟩
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

private theorem structure_cone_finiteType : LocallyOfFiniteType (structureOf k (Cone k)) := by
  have : Algebra.FiniteType k (Cone k) :=
    by
      classical
      exact ⟨⟨{coneS k, coneT k, coneU k}, by simpa using cone_generators k⟩⟩
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

private theorem vertex_not_smooth :
    letI := structure_cone_finiteType k
    coneVertex k ∉ (structureOf k (Cone k)).smoothLocus := by
  letI := structure_cone_finiteType k
  let f := CommRingCat.ofHom (algebraMap k (Cone k))
  let p := coneVertex k
  let q := PrimeSpectrum.comap f.hom p
  intro h
  let g : Localization.AtPrime q.asIdeal →+* Localization.AtPrime p.asIdeal :=
    Localization.localRingHom q.asIdeal p.asIdeal f.hom rfl
  have hs : @RingHom.FormallySmooth (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime p.asIdeal) _ _ g := by
    have hh : ((Spec.map f).stalkMap p).hom.FormallySmooth := h
    have hIso := (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso f p)).mp hh
    exact hIso
  let e : k ≃ₐ[k] Localization.AtPrime q.asIdeal :=
    IsLocalization.atUnits k q.asIdeal.primeCompl (fun a ha =>
      isUnit_iff_ne_zero.mpr (fun hz => ha (hz.symm ▸ q.asIdeal.zero_mem)))
  have he : (e : k →+* Localization.AtPrime q.asIdeal).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective e.bijective
  have hc := he.comp hs
  apply coneVertex_not_formallySmooth k
  rw [← RingHom.formallySmooth_algebraMap] 
  convert hc using 1
  ext a
  exact (Localization.localRingHom_to_map _ _ f.hom rfl a).symm

private noncomputable def overlapTensor :
    Cone k ⊗[k] ConePlane k →ₐ[k] ConeOverlap k :=
  Algebra.TensorProduct.lift (coneToOverlap k) (planeOverlapHom k) (fun x y => by exact Commute.all (coneToOverlap k x) (planeOverlapHom k y))

private theorem overlapTensor_surj : Function.Surjective (overlapTensor k) := by
  intro y
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (R := ConePlane k) (S := ConeOverlap k) (coneFiber k) y
  refine ⟨(coneS k ^ n) ⊗ₜ[k] a, ?_⟩
  rw [overlapTensor, Algebra.TensorProduct.lift_tmul, map_pow, coneToOverlap, coneLift_S]
  change zInv k ^ n * overlapMap k a = y
  have ha' : overlapMap k a = y * overlapMap k (coneFiber k) ^ n := ha.symm
  rw [ha']
  calc
    _ = y * (overlapMap k (coneFiber k) * zInv k) ^ n := by rw [mul_pow]; ring
    _ = y := by rw [z_inv, one_pow, mul_one]

set_option maxHeartbeats 1500000 in
private theorem overlap_closed :
    IsClosedImmersion (pullback.lift (toCone k) (toPlane k)
      (show toCone k ≫ structureOf k (Cone k) = toPlane k ≫ structureOf k (ConePlane k) by
        rw [algSpec_structure, algSpec_structure])) := by
  let e := pullbackSpecIso k (Cone k) (ConePlane k)
  have h :
      pullback.lift (toCone k) (toPlane k)
        (show toCone k ≫ structureOf k (Cone k) = toPlane k ≫ structureOf k (ConePlane k) by
          rw [algSpec_structure, algSpec_structure]) =
        algSpec k (overlapTensor k) ≫ e.inv := by
    dsimp only [e]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (coneToOverlap k).toRingHom) = _
      apply congrArg (fun g => Spec.map g)
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change coneToOverlap k x = overlapTensor k (x ⊗ₜ[k] 1)
      simp [overlapTensor]
    · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (planeOverlapHom k).toRingHom) = _
      apply congrArg (fun g => Spec.map g)
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change planeOverlapHom k x = overlapTensor k (1 ⊗ₜ[k] x)
      simp [overlapTensor]
  let f : Cone k ⊗[k] ConePlane k →ₐ[k] ConeOverlap k := overlapTensor k
  have hf : Function.Surjective f := overlapTensor_surj k
  have hc := algSpec_closed_comp_iso k (A := Cone k ⊗[k] ConePlane k) (B := ConeOverlap k)
    f hf e.symm
  exact h.symm ▸ hc

end ConeScheme

section TwoCharts

variable {A B W : Scheme.{u}} (l : W ⟶ A) (r : W ⟶ B)
  [hl : IsOpenImmersion l] [hr : IsOpenImmersion r]

include hl hr

private abbrev twoChart (A B : Scheme.{u}) : ULift.{u} Bool → Scheme.{u}
  | ⟨false⟩ => A
  | ⟨true⟩ => B

private noncomputable abbrev twoChartMap :
    ∀ i : ULift.{u} Bool, W ⟶ twoChart A B i
  | ⟨false⟩ => l
  | ⟨true⟩ => r

private noncomputable abbrev twoGlueCore : CategoryTheory.GlueData' Scheme.{u} where
  J := ULift Bool
  U := twoChart A B
  V _ _ _ := W
  f i _ _ := twoChartMap l r i
  f_mono i _ _ := by
    (obtain ⟨i⟩ := i; cases i)
    · exact IsOpenImmersion.mono l
    · exact IsOpenImmersion.mono r
  t _ _ _ := 𝟙 W
  t' i j k hij hik hjk := by (obtain ⟨i⟩ := i; cases i) <;> (obtain ⟨j⟩ := j; cases j) <;> (obtain ⟨k⟩ := k; cases k) <;> contradiction
  t_fac i j k hij hik hjk := by (obtain ⟨i⟩ := i; cases i) <;> (obtain ⟨j⟩ := j; cases j) <;> (obtain ⟨k⟩ := k; cases k) <;> contradiction
  t_inv _ _ _ := Category.comp_id _
  cocycle i j k hij hik hjk := by (obtain ⟨i⟩ := i; cases i) <;> (obtain ⟨j⟩ := j; cases j) <;> (obtain ⟨k⟩ := k; cases k) <;> contradiction

private noncomputable abbrev twoGlue : Scheme.GlueData.{u} where
  toGlueData :=
    { CategoryTheory.GlueData.ofGlueData' (twoGlueCore l r) with
      J := ULift.{u} Bool
      U := twoChart A B }
  f_open i j := by
    change IsOpenImmersion ((twoGlueCore l r).f' i j)
    dsimp only [CategoryTheory.GlueData'.f']
    split_ifs
    · infer_instance
    · haveI : IsOpenImmersion ((twoGlueCore l r).f i j ‹i ≠ j›) := by
        obtain ⟨i⟩ := i
        cases i
        · exact hl
        · exact hr
      exact IsOpenImmersion.comp _ _

private theorem twoOverlap_eq (i j : ULift.{u} Bool) (h : i ≠ j) :
    (twoGlue l r).V (i, j) = W := by
  simp only [twoGlue, CategoryTheory.GlueData.ofGlueData', dif_neg h, twoGlueCore]

private theorem twoOverlap_f (i j : ULift.{u} Bool) (h : i ≠ j) :
    eqToHom (twoOverlap_eq l r i j h).symm ≫ (twoGlue l r).f i j = twoChartMap l r i := by
  simp only [twoGlue, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
    dif_neg h, ← Category.assoc, twoGlueCore]
  exact (congrArg (fun f : W ⟶ W => f ≫ twoChartMap l r i)
    (eqToHom_trans _ _)).trans (Category.id_comp _)

private theorem twoOverlap_t (i j : ULift.{u} Bool) (h : i ≠ j) :
    eqToHom (twoOverlap_eq l r i j h).symm ≫ (twoGlue l r).t i j =
      eqToHom (twoOverlap_eq l r j i h.symm).symm := by
  let e := twoOverlap_eq l r i j h
  let e' := twoOverlap_eq l r j i (Ne.symm h)
  simp only [twoGlue, CategoryTheory.GlueData.ofGlueData', dif_neg h, twoGlueCore,
    Category.id_comp, ← Category.assoc]
  change (eqToHom e.symm ≫ eqToHom e) ≫ eqToHom e'.symm = eqToHom e'.symm
  have he : eqToHom e.symm ≫ eqToHom e = 𝟙 W := eqToHom_trans e.symm e
  exact (congrArg (fun f => f ≫ eqToHom e'.symm) he).trans (Category.id_comp _)

private abbrev twoChartTarget {S : Scheme.{u}} (a : A ⟶ S) (b : B ⟶ S) :
    ∀ i : ULift.{u} Bool, twoChart A B i ⟶ S
  | ⟨false⟩ => a
  | ⟨true⟩ => b

omit hl hr in
private theorem glue_hasMulticoequalizer (D : Scheme.GlueData.{u}) :
    HasMulticoequalizer D.toGlueData.diagram := inferInstance

private noncomputable def twoDesc {S : Scheme.{u}} (a : A ⟶ S) (b : B ⟶ S)
    (h : l ≫ a = r ≫ b) : (twoGlue l r).glued ⟶ S := by
  letI := glue_hasMulticoequalizer (twoGlue l r)
  exact Multicoequalizer.desc (twoGlue l r).toGlueData.diagram S (twoChartTarget a b) (by
      rintro ⟨i, j⟩
      change ULift.{u} Bool at i j
      change (twoGlue l r).f i j ≫ twoChartTarget a b i =
        ((twoGlue l r).t i j ≫ (twoGlue l r).f j i) ≫ twoChartTarget a b j
      by_cases e : i = j
      · subst j
        rw [(twoGlue l r).toGlueData.t_id, Category.id_comp]
      · apply (cancel_epi (eqToHom (twoOverlap_eq l r i j e).symm)).mp
        rw [← Category.assoc, twoOverlap_f l r i j e, ← Category.assoc, ← Category.assoc,
          twoOverlap_t l r i j e, twoOverlap_f l r j i (Ne.symm e)]
        obtain ⟨i⟩ := i
        obtain ⟨j⟩ := j
        cases i <;> cases j
        · exact (e rfl).elim
        · exact h
        · exact h.symm
        · exact (e rfl).elim)

private theorem twoDesc_false {S : Scheme.{u}} (a : A ⟶ S) (b : B ⟶ S)
    (h : l ≫ a = r ≫ b) :
    (twoGlue l r).ι ⟨false⟩ ≫ twoDesc l r a b h = a := by
  letI := glue_hasMulticoequalizer (twoGlue l r)
  unfold twoDesc
  exact Multicoequalizer.π_desc (twoGlue l r).toGlueData.diagram S (twoChartTarget a b) _ ⟨false⟩

private theorem twoDesc_true {S : Scheme.{u}} (a : A ⟶ S) (b : B ⟶ S)
    (h : l ≫ a = r ≫ b) :
    (twoGlue l r).ι ⟨true⟩ ≫ twoDesc l r a b h = b := by
  letI := glue_hasMulticoequalizer (twoGlue l r)
  unfold twoDesc
  exact Multicoequalizer.π_desc (twoGlue l r).toGlueData.diagram S (twoChartTarget a b) _ ⟨true⟩

private theorem twoPullback :
    IsPullback l r ((twoGlue l r).ι ⟨false⟩) ((twoGlue l r).ι ⟨true⟩) := by
  let D := twoGlue l r
  let i : ULift.{u} Bool := ⟨false⟩
  let j : ULift.{u} Bool := ⟨true⟩
  have e : i ≠ j := fun h => Bool.false_ne_true (congrArg ULift.down h)
  let c := D.vPullbackCone i j
  have hc : IsPullback c.fst c.snd (D.ι i) (D.ι j) :=
    IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)
  refine hc.of_iso' (eqToIso (twoOverlap_eq l r i j e).symm) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · change eqToHom (twoOverlap_eq l r i j e).symm ≫ D.f i j = l ≫ 𝟙 A
    rw [twoOverlap_f l r i j e, Category.comp_id]
  · change eqToHom (twoOverlap_eq l r i j e).symm ≫ (D.t i j ≫ D.f j i) = r ≫ 𝟙 B
    rw [← Category.assoc, twoOverlap_t l r i j e, twoOverlap_f l r j i e.symm, Category.comp_id]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end TwoCharts

section Diagonal

variable {X S A B W : Scheme.{u}} (s : X ⟶ S)
  (i : A ⟶ X) (j : B ⟶ X) (l : W ⟶ A) (r : W ⟶ B) (h : IsPullback l r i j)

private noncomputable def chartProductMap :
    pullback (i ≫ s) (j ≫ s) ⟶ pullback s s :=
  pullback.map _ _ _ _ i j (𝟙 _) (Category.comp_id _) (Category.comp_id _)

private theorem chartDiagonalPullback :
    IsPullback (l ≫ i)
      (pullback.lift l r (by rw [← Category.assoc, ← Category.assoc, h.w]))
      (pullback.diagonal s) (chartProductMap s i j) := by
  let m := pullback.lift l r (by rw [← Category.assoc, ← Category.assoc, h.w] :
    l ≫ (i ≫ s) = r ≫ (j ≫ s))
  have hw : (l ≫ i) ≫ pullback.diagonal s = m ≫ chartProductMap s i j := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, chartProductMap,
        pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, m]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, chartProductMap,
        pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, m, h.w]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_⟩⟩
  · intro c
    refine h.lift (c.snd ≫ pullback.fst _ _) (c.snd ≫ pullback.snd _ _) ?_
    have hf := congrArg (fun m => m ≫ pullback.fst s s) c.condition
    have hg := congrArg (fun m => m ≫ pullback.snd s s) c.condition
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
      Category.comp_id, chartProductMap, pullback.map, pullback.lift_fst, pullback.lift_snd, Category.assoc] at hf hg
    rw [Category.assoc, Category.assoc, ← hf, ← hg]
  · intro c
    rw [← Category.assoc, h.lift_fst]
    have hf := congrArg (fun m => m ≫ pullback.fst s s) c.condition
    simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id, chartProductMap,
      pullback.map, pullback.lift_fst] using hf.symm
  · intro c
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.lift_fst, h.lift_fst]
    · simp only [m, Category.assoc, pullback.lift_snd, h.lift_snd]
  · intro c t _ ht
    apply h.hom_ext
    · simpa only [m, Category.assoc, pullback.lift_fst, h.lift_fst] using
        congrArg (fun z => z ≫ pullback.fst (i ≫ s) (j ≫ s)) ht
    · simpa only [m, Category.assoc, pullback.lift_snd, h.lift_snd] using
        congrArg (fun z => z ≫ pullback.snd (i ≫ s) (j ≫ s)) ht

end Diagonal

section Separation

variable {X S : Scheme.{u}} (s : X ⟶ S) (U : X.OpenCover)

private theorem separated_of_chart_products
    (H : ∀ i j : U.I₀, ∃ (W : Scheme.{u}) (l : W ⟶ U.X i) (r : W ⟶ U.X j)
      (h : IsPullback l r (U.f i) (U.f j)),
      IsClosedImmersion (pullback.lift l r (by rw [← Category.assoc, ← Category.assoc, h.w] :
        l ≫ (U.f i ≫ s) = r ≫ (U.f j ≫ s)))) :
    IsSeparated s := by
  constructor
  let V := Scheme.Pullback.openCoverOfLeftRight U U s s
  apply MorphismProperty.of_zeroHypercover_target (P := @IsClosedImmersion) V
  rintro ⟨i, j⟩
  obtain ⟨W, l, r, hp, hc⟩ := H i j
  let d := pullback.diagonal s
  have hpb := chartDiagonalPullback s (U.f i) (U.f j) l r hp
  have he : chartProductMap s (U.f i) (U.f j) = V.f ⟨i, j⟩ := by
    simp [V, chartProductMap, Scheme.Pullback.openCoverOfLeftRight_f]
  have hpb' : IsPullback (l ≫ U.f i) (pullback.lift l r (by
      rw [← Category.assoc, ← Category.assoc, hp.w])) d (V.f ⟨i, j⟩) := he ▸ hpb
  let e := hpb'.isoPullback
  have heq := hpb'.isoPullback_hom_snd
  change IsClosedImmersion (pullback.snd d (V.f ⟨i, j⟩))
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e.hom _).mp
  change IsClosedImmersion (hpb'.isoPullback.hom ≫ pullback.snd d (V.f ⟨i, j⟩))
  exact heq.symm ▸ hc

end Separation

section ConeAssemble

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable (k : Type u) [Field k] [CharZero k]

private noncomputable abbrev coneGlue := twoGlue (toCone k) (toPlane k)
private noncomputable abbrev ConeScheme := (coneGlue k).glued
private noncomputable abbrev coneInclusion : affineSpec (Cone k) ⟶ ConeScheme k :=
  (coneGlue k).ι ⟨false⟩
private noncomputable abbrev planeInclusion : affineSpec (ConePlane k) ⟶ ConeScheme k :=
  (coneGlue k).ι ⟨true⟩

private instance coneInclusion_open : IsOpenImmersion (coneInclusion k) :=
  (coneGlue k).ι_isOpenImmersion ⟨false⟩

private instance planeInclusion_open : IsOpenImmersion (planeInclusion k) :=
  (coneGlue k).ι_isOpenImmersion ⟨true⟩

private noncomputable def coneStructure : ConeScheme k ⟶ affineSpec k :=
  twoDesc (toCone k) (toPlane k) (structureOf k (Cone k)) (structureOf k (ConePlane k))
    (by rw [algSpec_structure, algSpec_structure])

private theorem coneInclusion_structure :
    coneInclusion k ≫ coneStructure k = structureOf k (Cone k) :=
  twoDesc_false _ _ _ _ _

private theorem planeInclusion_structure :
    planeInclusion k ≫ coneStructure k = structureOf k (ConePlane k) :=
  twoDesc_true _ _ _ _ _

private instance coneScheme_finiteType : LocallyOfFiniteType (coneStructure k) := by
  letI : HasRingHomProperty (@LocallyOfFiniteType.{u}) (@RingHom.FiniteType.{u,u}) := inferInstance
  letI : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{u})
    (f := coneStructure k) (coneGlue k).openCover ?_
  intro i
  change ULift Bool at i
  obtain ⟨i⟩ := i
  cases i
  · change LocallyOfFiniteType (coneInclusion k ≫ coneStructure k)
    rw [coneInclusion_structure]
    exact structure_cone_finiteType k
  · change LocallyOfFiniteType (planeInclusion k ≫ coneStructure k)
    rw [planeInclusion_structure]
    have := structure_plane_smooth k
    infer_instance

private instance coneScheme_compact : CompactSpace (ConeScheme k) := by
  let U := (coneGlue k).openCover
  letI : ∀ i, CompactSpace (U.X i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (CompactSpace (affineSpec (Cone k)))
    · exact inferInstanceAs (CompactSpace (affineSpec (ConePlane k)))
  letI : Finite U.I₀ := inferInstanceAs (Finite (ULift.{u} Bool))
  exact U.compactSpace

private theorem closed_lift_congr {A B W S : Scheme.{u}} (l : W ⟶ A) (r : W ⟶ B)
    {a a' : A ⟶ S} {b b' : B ⟶ S} (ha : a = a') (hb : b = b')
    (h : l ≫ a' = r ≫ b') (h' : l ≫ a = r ≫ b)
    (hc : IsClosedImmersion (pullback.lift l r h)) :
    IsClosedImmersion (pullback.lift l r h') := by
  subst a'
  subst b'
  exact hc

private theorem coneScheme_separated : IsSeparated (coneStructure k) := by
  have hPull := @twoPullback _ _ _ (toCone k) (toPlane k) (toCone_open k) (toPlane_open k)
  apply separated_of_chart_products (coneStructure k) (coneGlue k).openCover
  rintro ⟨i⟩ ⟨j⟩
  cases i <;> cases j
  · refine ⟨_, 𝟙 _, 𝟙 _, IsKernelPair.id_of_mono (coneInclusion k), ?_⟩
    change IsClosedImmersion (pullback.diagonal (coneInclusion k ≫ coneStructure k))
    rw [coneInclusion_structure]
    infer_instance
  · refine ⟨_, toCone k, toPlane k, hPull, ?_⟩
    exact closed_lift_congr (toCone k) (toPlane k) (coneInclusion_structure k)
      (planeInclusion_structure k) _ _ (overlap_closed k)
  · refine ⟨_, toPlane k, toCone k, hPull.flip, ?_⟩
    apply closed_lift_congr (toPlane k) (toCone k) (planeInclusion_structure k)
      (coneInclusion_structure k) (by rw [algSpec_structure, algSpec_structure]) _
    let a := structureOf k (Cone k)
    let b := structureOf k (ConePlane k)
    let e := pullbackSymmetry a b
    have hcomm : toCone k ≫ a = toPlane k ≫ b := by
      change toCone k ≫ structureOf k (Cone k) = toPlane k ≫ structureOf k (ConePlane k)
      rw [algSpec_structure, algSpec_structure]
    have h : pullback.lift (toPlane k) (toCone k) hcomm.symm =
        pullback.lift (toCone k) (toPlane k) hcomm ≫ e.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        change _ ≫ pullback.fst b a = _ ≫ e.hom ≫ pullback.fst b a
        rw [pullback.lift_fst, show e.hom ≫ pullback.fst b a = pullback.snd a b from
          pullbackSymmetry_hom_comp_fst a b, pullback.lift_snd]
      · rw [Category.assoc]
        change _ ≫ pullback.snd b a = _ ≫ e.hom ≫ pullback.snd b a
        rw [pullback.lift_snd, show e.hom ≫ pullback.snd b a = pullback.fst a b from
          pullbackSymmetry_hom_comp_snd a b, pullback.lift_fst]
    change IsClosedImmersion (pullback.lift (toPlane k) (toCone k) hcomm.symm)
    rw [h]
    haveI : IsClosedImmersion (pullback.lift (toCone k) (toPlane k) hcomm) := overlap_closed k
    exact IsClosedImmersion.comp _ e.hom
  · refine ⟨_, 𝟙 _, 𝟙 _, IsKernelPair.id_of_mono (planeInclusion k), ?_⟩
    change IsClosedImmersion (pullback.diagonal (planeInclusion k ≫ coneStructure k))
    rw [planeInclusion_structure]
    infer_instance

private theorem z_ne_zero : coneFiber k ≠ 0 := MvPolynomial.X_ne_zero _
private theorem S_ne_zero : coneS k ≠ 0 := by
  intro h
  exact (pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := k) (0 : Fin 2)))
    (congrArg Subtype.val h)

private instance overlap_domain : IsDomain (ConeOverlap k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors (z_ne_zero k))

private theorem coneScheme_integral : IsIntegral (ConeScheme k) := by
  let U := (coneGlue k).openCover
  have hI (i : U.I₀) : IsIntegral (U.X i) := by
    obtain ⟨i⟩ := i
    cases i
    · exact inferInstanceAs (IsIntegral (affineSpec (Cone k)))
    · exact inferInstanceAs (IsIntegral (affineSpec (ConePlane k)))
  letI : ∀ i, IsReduced (U.X i) := fun i => letI := hI i; inferInstance
  haveI := IsReduced.of_openCover _ U
  let w : affineSpec (ConeOverlap k) := Classical.choice inferInstance
  let x := coneInclusion k (toCone k w)
  have hother : planeInclusion k (toPlane k w) = x :=
    by
      have hh := congrArg (fun f : affineSpec (ConeOverlap k) ⟶ ConeScheme k => f w)
        (twoPullback (toCone k) (toPlane k)).w.symm
      simpa only [Scheme.Hom.comp_apply] using hh
  have hx (i : U.I₀) : x ∈ (U.f i).opensRange := by
    obtain ⟨i⟩ := i
    cases i
    · exact ⟨toCone k w, rfl⟩
    · exact ⟨toPlane k w, hother⟩
  letI : IrreducibleSpace (ConeScheme k) := {
    toNonempty := ⟨x⟩
    toPreirreducibleSpace := PreirreducibleSpace.of_isOpenCover
      (U := fun i => (U.f i).opensRange)
      (fun i j _ h => (Set.disjoint_left.mp (show Disjoint ((U.f i).opensRange : Set _) _ from
        TopologicalSpace.Opens.coe_disjoint.mpr h) (hx i) (hx j)))
      U.isOpenCover_opensRange
      (fun i => by
        letI := hI i
        let e := IsOpenImmersion.isoOfRangeEq (U.f i) (U.f i).opensRange.ι (by simp)
        have hi : IrreducibleSpace ((U.f i).opensRange : Scheme) :=
          e.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
        exact hi.toPreirreducibleSpace) }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem spec_normal_stalk {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p : affineSpec R) : IsIntegrallyClosed ((affineSpec R).presheaf.stalk p) := by
  let q : PrimeSpectrum R := p
  haveI : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ q.asIdeal.primeCompl_le_nonZeroDivisors
  let e : (affineSpec R).presheaf.stalk p ≅ CommRingCat.of (Localization.AtPrime q.asIdeal) :=
    Spec.stalkIso (.of R) q
  exact IsIntegrallyClosed.of_equiv e.symm.commRingCatIsoToRingEquiv

private theorem coneScheme_normal (p : ConeScheme k) :
    IsIntegrallyClosed ((ConeScheme k).presheaf.stalk p) := by
  obtain ⟨i, q, rfl⟩ := (coneGlue k).ι_jointly_surjective p
  have h : IsIntegrallyClosed (((coneGlue k).toGlueData.U i).presheaf.stalk q) := by
    obtain ⟨i⟩ := i
    cases i
    · letI := cone_normal k
      exact spec_normal_stalk (R := Cone k) q
    · exact spec_normal_stalk (R := ConePlane k) q
  letI : IsIntegrallyClosed (((coneGlue k).U i).presheaf.stalk q) := h
  letI : IsOpenImmersion ((coneGlue k).ι i) := (coneGlue k).ι_isOpenImmersion i
  exact IsIntegrallyClosed.of_equiv (asIso ((coneGlue k).ι i |>.stalkMap q)).symm.commRingCatIsoToRingEquiv

private theorem coneScheme_quotient :
    OMA.S_mo_481251.HasQuotientNeighbourhood (coneStructure k)
      (coneInclusion k (coneVertex k)) :=
  ⟨ConePlane k, inferInstance, inferInstance, inferInstance,
    Subgroup.zpowers (coneSign k), inferInstance, coneGroupFinite k,
    (Subgroup.zpowers (coneSign k)).subtype, structure_plane_smooth k,
    coneInclusion k, inferInstance, coneInclusion_structure k, coneVertex k, rfl⟩

private theorem smoothLocus_congr {A S : Scheme.{u}} {f g : A ⟶ S}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

private theorem cone_not_smooth :
    coneInclusion k (coneVertex k) ∉ (coneStructure k).smoothLocus := by
  letI := structure_cone_finiteType k
  intro hp
  have hp' : coneVertex k ∈ (coneInclusion k) ⁻¹ᵁ (coneStructure k).smoothLocus := hp
  rw [(coneInclusion k).preimage_smoothLocus_eq,
    smoothLocus_congr (coneInclusion_structure k)] at hp'
  exact vertex_not_smooth k hp'

private theorem open_range_smooth {A X S : Scheme.{u}} (f : A ⟶ X) (s : X ⟶ S)
    [IsOpenImmersion f] [LocallyOfFinitePresentation s] [Smooth (f ≫ s)] :
    Set.range f ⊆ s.smoothLocus := by
  rintro _ ⟨p, rfl⟩
  change p ∈ f ⁻¹ᵁ s.smoothLocus
  rw [f.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

private noncomputable abbrev otherInclusion := toConeOther k ≫ coneInclusion k
private noncomputable abbrev overlapInclusion := toCone k ≫ coneInclusion k

private instance otherInclusion_open : IsOpenImmersion (otherInclusion k) := by
  letI : IsIso (algSpec k (coneSwap k).toAlgHom) :=
    inferInstanceAs (IsIso (Spec.map (coneSwap k).toRingEquiv.toCommRingCatIso.hom))
  have ho : IsOpenImmersion (toConeOther k) :=
    IsOpenImmersion.comp (toCone k) (algSpec k (coneSwap k).toAlgHom)
  exact IsOpenImmersion.comp (toConeOther k) (coneInclusion k)

private instance overlapInclusion_open : IsOpenImmersion (overlapInclusion k) :=
  IsOpenImmersion.comp (toCone k) (coneInclusion k)

private theorem plane_smooth_range : Set.range (planeInclusion k) ⊆ (coneStructure k).smoothLocus := by
  haveI : Smooth (planeInclusion k ≫ coneStructure k) :=
    (planeInclusion_structure k).symm ▸ structure_plane_smooth k
  exact open_range_smooth (planeInclusion k) (coneStructure k)

private theorem overlap_smooth_range : Set.range (overlapInclusion k) ⊆ (coneStructure k).smoothLocus := by
  haveI : Smooth (overlapInclusion k ≫ coneStructure k) := by
    change Smooth ((toCone k ≫ coneInclusion k) ≫ coneStructure k)
    rw [Category.assoc, coneInclusion_structure, algSpec_structure]
    exact structure_overlap_smooth k
  exact open_range_smooth (overlapInclusion k) (coneStructure k)

private theorem other_smooth_range : Set.range (otherInclusion k) ⊆ (coneStructure k).smoothLocus := by
  haveI : Smooth (otherInclusion k ≫ coneStructure k) := by
    change Smooth (((toCone k ≫ algSpec k (coneSwap k).toAlgHom) ≫ coneInclusion k) ≫ coneStructure k)
    rw [Category.assoc, Category.assoc, coneInclusion_structure, algSpec_structure, algSpec_structure]
    exact structure_overlap_smooth k
  exact open_range_smooth (otherInclusion k) (coneStructure k)

private theorem cone_scheme_points (x : ConeScheme k)
    (hx : x ≠ coneInclusion k (coneVertex k)) :
    x ∈ Set.range (planeInclusion k) ∨ x ∈ Set.range (overlapInclusion k) ∨
    x ∈ Set.range (otherInclusion k) := by
  obtain ⟨i, p, rfl⟩ := (coneGlue k).ι_jointly_surjective x
  obtain ⟨i⟩ := i
  cases i
  · have hp : p ≠ coneVertex k := fun h => hx (congrArg (coneInclusion k) h)
    by_cases hs : coneS k ∈ p.asIdeal
    · have hu : coneU k ∉ p.asIdeal := fun h => hp (eq_vertex_of_mem k hs h)
      obtain ⟨q, hq⟩ := (toConeOther_range k).ge hu
      exact Or.inr (Or.inr ⟨q, congrArg (coneInclusion k) hq⟩)
    · obtain ⟨q, hq⟩ := (toCone_range k).ge hs
      exact Or.inr (Or.inl ⟨q, congrArg (coneInclusion k) hq⟩)
  · exact Or.inl ⟨p, rfl⟩

private theorem cone_scheme_unique_singularity :
    ((coneStructure k).smoothLocus : Set (ConeScheme k)) =
      ({coneInclusion k (coneVertex k)} : Set (ConeScheme k))ᶜ := by
  ext x
  change x ∈ (coneStructure k).smoothLocus ↔ x ≠ coneInclusion k (coneVertex k)
  constructor
  · rintro hx rfl
    exact cone_not_smooth k hx
  · intro hx
    rcases cone_scheme_points k x hx with h | h | h
    · exact plane_smooth_range k h
    · exact overlap_smooth_range k h
    · exact other_smooth_range k h

private noncomputable def chartInSmooth {A X S : Scheme.{u}} (f : A ⟶ X) (s : X ⟶ S)
    [LocallyOfFinitePresentation s] (h : Set.range f ⊆ s.smoothLocus) : A ⟶ s.smoothLocus :=
  IsOpenImmersion.lift s.smoothLocus.ι f (by simpa using h)

private instance chartInSmooth_open {A X S : Scheme.{u}} (f : A ⟶ X) (s : X ⟶ S)
    [IsOpenImmersion f] [LocallyOfFinitePresentation s] (h : Set.range f ⊆ s.smoothLocus) :
    IsOpenImmersion (chartInSmooth f s h) :=
  by
    haveI : IsOpenImmersion (chartInSmooth f s h ≫ s.smoothLocus.ι) := by
      unfold chartInSmooth
      rw [IsOpenImmersion.lift_fac]
      exact ‹IsOpenImmersion f›
    exact IsOpenImmersion.of_comp _ s.smoothLocus.ι

private noncomputable abbrev planeInSmooth :=
  chartInSmooth (planeInclusion k) (coneStructure k) (plane_smooth_range k)
private noncomputable abbrev overlapInSmooth :=
  chartInSmooth (overlapInclusion k) (coneStructure k) (overlap_smooth_range k)
private noncomputable abbrev otherInSmooth :=
  chartInSmooth (otherInclusion k) (coneStructure k) (other_smooth_range k)

private noncomputable def smoothCharts : Fin 3 → ((coneStructure k).smoothLocus : Scheme).Opens :=
  ![(planeInSmooth k).opensRange, (overlapInSmooth k).opensRange, (otherInSmooth k).opensRange]

private theorem smoothCharts_affine (j : Fin 3) : IsAffineOpen (smoothCharts k j) := by
  fin_cases j
  · exact isAffineOpen_opensRange (planeInSmooth k)
  · exact isAffineOpen_opensRange (overlapInSmooth k)
  · exact isAffineOpen_opensRange (otherInSmooth k)

private theorem smoothCharts_nonempty (j : Fin 3) : Nonempty (smoothCharts k j) := by
  fin_cases j
  · change Nonempty (planeInSmooth k).opensRange
    let x : affineSpec (ConePlane k) := Classical.choice inferInstance
    exact ⟨⟨_, ⟨x, rfl⟩⟩⟩
  · change Nonempty (overlapInSmooth k).opensRange
    let x : affineSpec (ConeOverlap k) := Classical.choice inferInstance
    exact ⟨⟨_, ⟨x, rfl⟩⟩⟩
  · change Nonempty (otherInSmooth k).opensRange
    let x : affineSpec (ConeOverlap k) := Classical.choice inferInstance
    exact ⟨⟨_, ⟨x, rfl⟩⟩⟩

private theorem smoothCharts_cover : iSup (smoothCharts k) = ⊤ := by
  rw [← top_le_iff]
  intro x _
  have hx : x.val ≠ coneInclusion k (coneVertex k) :=
    fun h => cone_not_smooth k (h ▸ x.property)
  have ht {A : Scheme.{u}} (f : A ⟶ ConeScheme k)
      (h : Set.range f ⊆ (coneStructure k).smoothLocus) (p : A) (e : f p = x.val) :
      chartInSmooth f (coneStructure k) h p = x := by
    apply Subtype.ext
    change ((chartInSmooth f (coneStructure k) h ≫ (coneStructure k).smoothLocus.ι) p) = x.val
    rwa [chartInSmooth, IsOpenImmersion.lift_fac]
  rcases cone_scheme_points k x.val hx with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · apply le_iSup (smoothCharts k) 0
    change x ∈ (planeInSmooth k).opensRange
    exact ⟨p, ht _ _ p hp⟩
  · apply le_iSup (smoothCharts k) 1
    change x ∈ (overlapInSmooth k).opensRange
    exact ⟨p, ht _ _ p hp⟩
  · apply le_iSup (smoothCharts k) 2
    change x ∈ (otherInSmooth k).opensRange
    exact ⟨p, ht _ _ p hp⟩

private theorem normal_opensRange {R : Type u} [CommRing R] [IsIntegrallyClosed R] {X : Scheme.{u}}
    (f : affineSpec R ⟶ X) [IsOpenImmersion f] : IsIntegrallyClosed Γ(X, f.opensRange) := by
  have h : f ''ᵁ (⊤ : (affineSpec R).Opens) = f.opensRange := by simp
  let e : Γ(X, f.opensRange) ≅ Γ(affineSpec R, ⊤) :=
    eqToIso (congrArg (fun U => Γ(X, U)) h.symm) ≪≫ f.appIso ⊤
  exact IsIntegrallyClosed.of_equiv (e ≪≫ Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv

private theorem smoothCharts_normal (j : Fin 3) :
    IsIntegrallyClosed Γ((coneStructure k).smoothLocus, smoothCharts k j) := by
  letI : IsIntegrallyClosed (ConeOverlap k) :=
    isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors (z_ne_zero k))
  fin_cases j
  · exact normal_opensRange (planeInSmooth k)
  · exact normal_opensRange (overlapInSmooth k)
  · exact normal_opensRange (otherInSmooth k)

end ConeAssemble

private abbrev ConeField := ULift.{u} ℂ

private instance : CharZero (ConeField.{u}) := ⟨by
  intro a b hab
  let e : ConeField.{u} ≃+* ℂ := ULift.ringEquiv
  have hcast : (a : ℂ) = (b : ℂ) := by
    simpa only [map_natCast] using congrArg e hab
  exact Nat.cast_injective hcast⟩

private theorem cone_counterexample :
    ∃ (_ : IsAlgClosed (ConeField.{u})) (X : Scheme.{u})
      (s : X ⟶ Spec (CommRingCat.of (ConeField.{u})))
      (_ : IsIntegral X) (_ : IsSeparated s) (_ : LocallyOfFiniteType s) (_ : QuasiCompact s)
      (_ : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (p : X)
      (_ : (s.smoothLocus : Set X) = ({p} : Set X)ᶜ)
      (_ : OMA.S_mo_481251.HasQuotientNeighbourhood s p)
      (i : Spec (CommRingCat.of (MvPolynomial (Fin 2) (ConeField.{u}))) ⟶ s.smoothLocus)
      (_ : IsOpenImmersion i) (U : Fin 3 → (s.smoothLocus : Scheme).Opens)
      (_ : ∀ j, IsAffineOpen (U j)) (_ : ∀ j, Nonempty (U j))
      (_ : iSup U = ⊤), ∀ j, IsIntegrallyClosed Γ(s.smoothLocus, U j) := by
  let k := ConeField.{u}
  have hAC : IsAlgClosed k := by
    refine ⟨fun p => ?_⟩
    let e : k ≃+* ℂ := ULift.ringEquiv
    have h := (IsAlgClosed.splits (p.map e.toRingHom)).map e.symm.toRingHom
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id k :=
      RingHom.ext e.symm_apply_apply
    rwa [Polynomial.map_map, he, Polynomial.map_id] at h
  exact ⟨hAC, ConeScheme k, coneStructure k, coneScheme_integral k,
    coneScheme_separated k, inferInstance, (quasiCompact_iff_compactSpace _).mpr inferInstance,
    coneScheme_normal k, coneInclusion k (coneVertex k), cone_scheme_unique_singularity k,
    coneScheme_quotient k, planeInSmooth k, inferInstance, smoothCharts k,
    smoothCharts_affine k, smoothCharts_nonempty k, smoothCharts_cover k, smoothCharts_normal k⟩


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481251.main) := by
  intro h
  obtain ⟨hAC, X, s, hI, hSep, hFT, hQC, hN, p, hp, hq, i, hi, U, hU, he, hcover, hn⟩ :=
    cone_counterexample
  haveI : Nonempty (s.smoothLocus : Scheme) := Nonempty.map i inferInstance
  haveI : IsIntegral (s.smoothLocus : Scheme) :=
    isIntegral_of_isOpenImmersion s.smoothLocus.ι
  exact h _ X s hN p hp hq (simply_connected_of_plane_chart U hU he hcover hn i)
