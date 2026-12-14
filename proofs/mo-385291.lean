import OMAStatements.S_mo_385291
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.Polynomial.Reverse

/-
Crux. For each universe u, every infinite field k : Type u, every scheme T
in universe u, and every family fₙ : ℙ¹(k⟦t⟧/(t^(n+1))) ⟶ T indexed by n : ℕ
such that for all m ≤ n the restriction of fₙ to level m equals fₘ,
for every affine open V of T containing f₀(0), there exist W ∈ k⟦t⟧[x]
with W(0,0) ≠ 0 and q : Spec(k⟦t⟧[x,1/W]) ⟶ V such that for each n : ℕ
the reduction of q modulo t^(n+1), followed by V ⟶ T, equals the restriction
of fₙ to the principal open D(W mod t^(n+1)) of the standard affine chart.

Apply this to the pullback of a putative colimit cocone of the line in the
plane by the symmetric square map. The maps on the two ordered charts must
agree after passing to the common completion at the origin. On the other
hand, a conic through two distinct points of the special line supplies
branches that can be distinguished in the plane doubled along its complement.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291

open HomogeneousLocalization

open scoped TensorProduct HomogeneousIdeal

universe u v

noncomputable section

/- The tensor product keeps the two series variables independent. Its
injection into iterated power series will detect equality of maps into
an affine open, even after inverting both chart denominators. -/
private def powerSeriesTensor (k : Type u) [Field k] :
    PowerSeries k ⊗[k] PowerSeries k →ₐ[k] PowerSeries (PowerSeries k) :=
  Algebra.TensorProduct.lift
    ({ toRingHom := PowerSeries.C
       commutes' := fun x => (PowerSeries.algebraMap_apply (r := x)).symm } :
      PowerSeries k →ₐ[k] PowerSeries (PowerSeries k))
    (PowerSeries.mapAlgHom (Algebra.ofId k (PowerSeries k)))
    (fun _ _ => Commute.all _ _)

private theorem coeff_powerSeriesTensor_tmul (k : Type u) [Field k]
    (a b : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesTensor k (a ⊗ₜ[k] b)) =
      PowerSeries.coeff n b • a := by
  rw [powerSeriesTensor, Algebra.TensorProduct.lift_tmul]
  change PowerSeries.coeff n (PowerSeries.C a * PowerSeries.mapAlgHom _ b) = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    Algebra.smul_def, mul_comm]
  rfl

private theorem powerSeriesTensor_injective (k : Type u) [Field k] :
    Function.Injective (powerSeriesTensor k) := by
  classical
  apply (injective_iff_map_eq_zero (powerSeriesTensor k)).2
  intro x hx
  let basis := Module.Free.chooseBasis k (PowerSeries k)
  obtain ⟨v, rfl⟩ := TensorProduct.eq_repr_basis_left basis x
  suffices v = 0 by simp [this]
  apply Finsupp.ext
  intro i
  apply PowerSeries.ext
  intro n
  by_cases hi : i ∈ v.support
  · have h := congrArg (fun y => basis.coord i (PowerSeries.coeff n y)) hx
    simp only [Finsupp.sum, map_sum, coeff_powerSeriesTensor_tmul, map_smul,
      map_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j hj hji
      simp [Ne.symm hji]
    · exact fun hh => (hh hi).elim
  · simp [Finsupp.notMem_support_iff.mp hi]

private def powerSeriesDominant (k : Type u) [Field k] :
    Spec (.of (PowerSeries (PowerSeries k))) ⟶ Spec (.of (PowerSeries k ⊗[k] PowerSeries k)) :=
  Spec.map (CommRingCat.ofHom (powerSeriesTensor k).toRingHom)

private def pullCocone {G F : ℕ ⥤ Scheme.{u}} (α : G ⟶ F) (c : Cocone F) : Cocone G where
  pt := c.pt
  ι := α ≫ c.ι

private def restrictCocone {D : ℕ ⥤ Scheme.{u}} (c : Cocone D) (U : c.pt.Opens)
    (h : ∀ n, Set.range (c.ι.app n) ⊆ Set.range U.ι) : Cocone D where
  pt := U.toScheme
  ι := {
    app n := IsOpenImmersion.lift U.ι (c.ι.app n) (h n)
    naturality i j f := by
      rw [← cancel_mono U.ι]
      simp }

private def localColimitOfAffineUniversal {D : ℕ ⥤ Scheme.{u}} (c : Cocone D) (a : D.obj 0)
    (hc : ∀ x : c.pt, x ⤳ c.ι.app 0 a)
    (hD : ∀ n (x : D.obj n), x ⤳ D.map (homOfLE (Nat.zero_le n)) a)
    (hAffine : ∀ s : Cocone D, IsAffine s.pt →
      ∃! f : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ f = s.ι.app n) : IsColimit c := by
  apply IsColimit.ofExistsUnique
  intro s
  obtain ⟨V, hV, ha, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := s.pt) (U := ⊤) (x := s.ι.app 0 a) (by simp)
  have hVrange : ∀ n, Set.range (s.ι.app n) ⊆ Set.range V.ι := by
    intro n y hy
    obtain ⟨x, rfl⟩ := hy
    have h := (hD n x).map (s.ι.app n).continuous
    have heq : s.ι.app n (D.map (homOfLE (Nat.zero_le n)) a) = s.ι.app 0 a :=
      congrArg (fun e : D.obj 0 ⟶ s.pt => e a) (s.w (homOfLE (Nat.zero_le n)))
    rw [heq] at h
    exact ⟨⟨_, h.mem_open V.2 ha⟩, rfl⟩
  let t := restrictCocone s V hVrange
  obtain ⟨f, hf, huniq⟩ := hAffine t hV
  have hfac (n : ℕ) : c.ι.app n ≫ f ≫ V.ι = s.ι.app n := by
    calc
      _ = (c.ι.app n ≫ f) ≫ V.ι := (Category.assoc _ _ _).symm
      _ = t.ι.app n ≫ V.ι := congrArg (· ≫ V.ι) (hf n)
      _ = s.ι.app n := IsOpenImmersion.lift_fac V.ι (s.ι.app n) (hVrange n)
  refine ⟨f ≫ V.ι, hfac, ?_⟩
  intro g hg
  have hgrange : Set.range g ⊆ Set.range V.ι := by
    rintro y ⟨x, rfl⟩
    have h := (hc x).map g.continuous
    have heq : g (c.ι.app 0 a) = s.ι.app 0 a :=
      congrArg (fun e : D.obj 0 ⟶ s.pt => e a) (hg 0)
    rw [heq] at h
    exact ⟨⟨_, h.mem_open V.2 ha⟩, rfl⟩
  let g' := IsOpenImmersion.lift V.ι g hgrange
  have hgf : g' = f := huniq g' fun n => by
    change c.ι.app n ≫ g' = IsOpenImmersion.lift V.ι (s.ι.app n) (hVrange n)
    rw [← cancel_mono V.ι, Category.assoc]
    simpa [g'] using hg n
  calc
    g = g' ≫ V.ι := (IsOpenImmersion.lift_fac V.ι g hgrange).symm
    _ = f ≫ V.ι := congrArg (· ≫ V.ι) hgf

private def affineCocone {D : ℕ ⥤ CommRingCat.{u}ᵒᵖ}
    (s : Cocone (D ⋙ Scheme.Spec)) (Y : CommRingCat.{u}ᵒᵖ)
    (f : s.pt ⟶ Scheme.Spec.obj Y) : Cocone D where
  pt := Y
  ι := {
    app n := Scheme.Spec.preimage (s.ι.app n ≫ f)
    naturality i j g := by
      apply Scheme.Spec.map_injective
      change Scheme.Spec.map (D.map g ≫ Scheme.Spec.preimage (s.ι.app j ≫ f)) =
        Scheme.Spec.map (Scheme.Spec.preimage (s.ι.app i ≫ f))
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
      change (D ⋙ Scheme.Spec).map g ≫ s.ι.app j ≫ f = s.ι.app i ≫ f
      rw [← Category.assoc, s.w] }

private theorem colimitForAffineTargets {D : ℕ ⥤ CommRingCat.{u}ᵒᵖ} {c : Cocone D}
    (hc : IsColimit c) (s : Cocone (D ⋙ Scheme.Spec)) (hs : IsAffine s.pt) :
    ∃! f : (Scheme.Spec.mapCocone c).pt ⟶ s.pt,
      ∀ n, (Scheme.Spec.mapCocone c).ι.app n ≫ f = s.ι.app n := by
  letI : IsAffine s.pt := hs
  let e := s.pt.isoSpec
  let t := affineCocone s (Opposite.op Γ(s.pt, ⊤)) e.hom
  let g := hc.desc t
  have hf (n : ℕ) : (Scheme.Spec.mapCocone c).ι.app n ≫ Scheme.Spec.map g =
      s.ι.app n ≫ e.hom := by
    change Scheme.Spec.map (c.ι.app n) ≫ Scheme.Spec.map g = _
    rw [← Functor.map_comp, show c.ι.app n ≫ g = t.ι.app n from hc.fac t n]
    change Scheme.Spec.map (Scheme.Spec.preimage (s.ι.app n ≫ e.hom)) = _
    rw [Functor.map_preimage]
  refine ⟨Scheme.Spec.map g ≫ e.inv, ?_, ?_⟩
  · intro n
    change Scheme.Spec.map (c.ι.app n) ≫ Scheme.Spec.map g ≫ e.inv = s.ι.app n
    calc
      _ = (Scheme.Spec.map (c.ι.app n) ≫ Scheme.Spec.map g) ≫ e.inv :=
        (Category.assoc _ _ _).symm
      _ = (s.ι.app n ≫ e.hom) ≫ e.inv := congrArg (· ≫ e.inv) (hf n)
      _ = s.ι.app n := by simp
  · intro f h
    have hg : Scheme.Spec.preimage (f ≫ e.hom) = g := by
      apply hc.hom_ext
      intro n
      apply Scheme.Spec.map_injective
      simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, t, g,
        affineCocone, IsColimit.fac]
      simpa [← Category.assoc] using congrArg (· ≫ e.hom) (h n)
    have hh : f ≫ e.hom = Scheme.Spec.map g := by
      rw [← hg]
      exact (Scheme.Spec.map_preimage _).symm
    calc
      f = (f ≫ e.hom) ≫ e.inv := by simp
      _ = Scheme.Spec.map g ≫ e.inv := congrArg (· ≫ e.inv) hh

private def localSpecColimit {D : ℕ ⥤ CommRingCat.{u}ᵒᵖ} {c : Cocone D}
    (hc : IsColimit c) (a : (D ⋙ Scheme.Spec).obj 0)
    (h : ∀ x : (Scheme.Spec.mapCocone c).pt, x ⤳ (Scheme.Spec.mapCocone c).ι.app 0 a)
    (hD : ∀ n (x : (D ⋙ Scheme.Spec).obj n),
      x ⤳ (D ⋙ Scheme.Spec).map (homOfLE (Nat.zero_le n)) a) :
    IsColimit (Scheme.Spec.mapCocone c) :=
  localColimitOfAffineUniversal _ a h hD (colimitForAffineTargets hc)

private def adicDiagram {R : Type u} [CommRing R] (I : Ideal R) : ℕ ⥤ CommRingCat.{u}ᵒᵖ where
  obj n := Opposite.op (.of (R ⧸ I ^ n))
  map f := (CommRingCat.ofHom (Ideal.Quotient.factorPow I f.le)).op
  map_id n := by
    apply Quiver.Hom.unop_inj
    ext x
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext x
    rfl

private def adicCocone {R : Type u} [CommRing R] (I : Ideal R) : Cocone (adicDiagram I) where
  pt := Opposite.op (.of (AdicCompletion I R))
  ι := {
    app n := (CommRingCat.ofHom (AdicCompletion.evalₐ I n).toRingHom).op
    naturality m n f := by
      apply Quiver.Hom.unop_inj
      ext x
      change Ideal.Quotient.factorPow I f.le (AdicCompletion.evalₐ I n x) =
        AdicCompletion.evalₐ I m x
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)),
        ← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)),
        AdicCompletion.eval_apply, AdicCompletion.eval_apply, ← x.property f.le]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
      rw [← hy]
      rfl }

private def adicIsColimit {R : Type u} [CommRing R] (I : Ideal R) : IsColimit (adicCocone I) := by
  apply IsColimit.ofExistsUnique
  intro s
  let f (n : ℕ) : s.pt.unop →+* R ⧸ I ^ n := (s.ι.app n).unop.hom
  have hf {m n : ℕ} (hle : m ≤ n) : (Ideal.Quotient.factorPow I hle).comp (f n) = f m := by
    have h := congrArg Quiver.Hom.unop (s.w (homOfLE hle))
    exact congrArg CommRingCat.Hom.hom h
  let g := AdicCompletion.liftRingHom I f hf
  refine ⟨(CommRingCat.ofHom g).op, ?_, ?_⟩
  · intro n
    apply Quiver.Hom.unop_inj
    ext x
    exact AdicCompletion.evalₐ_liftRingHom I f hf n x
  · intro g' hg'
    apply Quiver.Hom.unop_inj
    ext x
    apply Subtype.ext
    funext n
    have h : AdicCompletion.evalₐ I n (g'.unop x) = AdicCompletion.evalₐ I n (g x) := by
      have h := congrArg (fun v => v.unop x) (hg' n)
      change AdicCompletion.evalₐ I n (g'.unop x) = f n x at h
      simpa only [g, AdicCompletion.evalₐ_liftRingHom] using h
    let e := Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm)
    have he (a : AdicCompletion I R) : e (AdicCompletion.evalₐ I n a) = a.val n :=
      AdicCompletion.factor_evalₐ_eq_eval I a _
    exact (he _).symm.trans ((congrArg e h).trans (he _))

private def positiveStages : ℕ ⥤ ℕ := Monotone.functor (f := Nat.succ) (fun _ _ h => Nat.succ_le_succ h)

private instance : positiveStages.Final := by
  apply Functor.final_of_exists_of_isFiltered
  · exact fun n => ⟨n, ⟨homOfLE (show n ≤ positiveStages.obj n from Nat.le_succ n)⟩⟩
  · intro d n f g
    exact ⟨n, 𝟙 n, Subsingleton.elim _ _⟩

private theorem primePowerQuotientSubsingleton {R : Type u} [CommRing R]
    (I : Ideal R) [I.IsMaximal] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (PrimeSpectrum (R ⧸ I ^ n)) := by
  let f := Ideal.Quotient.mk (I ^ n)
  have h_range : Set.range (PrimeSpectrum.comap f) = {⟨I, inferInstance⟩} := by
    rw [range_comap_of_surjective _ _ (Ideal.Quotient.mk_surjective)]
    change PrimeSpectrum.zeroLocus (↑(RingHom.ker (Ideal.Quotient.mk (I ^ n))) : Set R) = _
    rw [Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow _ hn, PrimeSpectrum.zeroLocus_eq_singleton]
  constructor
  intro a b
  apply PrimeSpectrum.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
  have ha : PrimeSpectrum.comap f a ∈ ({⟨I, inferInstance⟩} : Set (PrimeSpectrum R)) :=
    h_range ▸ Set.mem_range_self a
  have hb : PrimeSpectrum.comap f b ∈ ({⟨I, inferInstance⟩} : Set (PrimeSpectrum R)) :=
    h_range ▸ Set.mem_range_self b
  exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm

private def adicSpecIsColimit {R : Type u} [CommRing R]
    (I : Ideal R) [I.IsMaximal] [hLocal : IsLocalRing (AdicCompletion I R)] :
    IsColimit (Scheme.Spec.mapCocone ((adicCocone I).whisker positiveStages)) := by
  let c := (adicCocone I).whisker positiveStages
  let hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv positiveStages _).symm (adicIsColimit I)
  let x := IsLocalRing.closedPoint (AdicCompletion I R)
  have hx : x ∈ Set.range ((Scheme.Spec.mapCocone c).ι.app 0) := by
    let π := (AdicCompletion.evalₐ I 1).toRingHom
    change x ∈ Set.range (PrimeSpectrum.comap π)
    rw [range_comap_of_surjective _ _ (AdicCompletion.surjective_evalₐ I 1)]
    change RingHom.ker π ≤ x.asIdeal
    letI : Nontrivial (R ⧸ I ^ 1) := by
      rw [pow_one]
      infer_instance
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π)
  let a := Classical.choose hx
  have ha := Classical.choose_spec hx
  apply localSpecColimit hc a
  · intro y
    rw [ha]
    change (y : PrimeSpectrum (AdicCompletion I R)) ⤳ x
    exact @IsLocalRing.specializes_closedPoint (AdicCompletion I R) _ hLocal y
  · intro n y
    let hsub : Subsingleton (PrimeSpectrum (R ⧸ I ^ (n + 1))) :=
      primePowerQuotientSubsingleton I (n + 1) (Nat.succ_ne_zero n)
    exact specializes_of_eq (@Subsingleton.elim (PrimeSpectrum (R ⧸ I ^ (n + 1))) hsub y _)

private theorem varIdeal_eq_ker (σ : Type*) (k : Type u) [Field k] :
    MvPolynomial.idealOfVars σ k = RingHom.ker MvPolynomial.constantCoeff := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars σ k), MvPolynomial.mem_pow_idealOfVars_iff']
  change (∀ x, Finsupp.degree x < 1 → MvPolynomial.coeff x p = 0) ↔ MvPolynomial.coeff 0 p = 0
  constructor
  · exact fun h => h 0 (by simp)
  · intro h x hx
    have hzero : Finsupp.degree x = 0 := Nat.lt_one_iff.mp hx
    have e : x = 0 := (Finsupp.degree_eq_zero_iff x).mp hzero
    simpa only [e] using h

private theorem varIdeal_isMaximal (σ : Type*) (k : Type u) [Field k] :
    (MvPolynomial.idealOfVars σ k).IsMaximal := by
  rw [varIdeal_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective MvPolynomial.constantCoeff fun r =>
    ⟨MvPolynomial.C r, MvPolynomial.constantCoeff_C σ r⟩

private def iteratedSeriesEquivCompletion (k : Type u) [Field k] :
    PowerSeries (PowerSeries k) ≃+*
      AdicCompletion (MvPolynomial.idealOfVars (Option Unit) k) (MvPolynomial (Option Unit) k) :=
  (MvPowerSeries.optionEquivLeft Unit k).toRingEquiv.symm.trans
    (MvPowerSeries.toAdicCompletionAlgEquiv (Option Unit) k).toRingEquiv

private def bivariateAdicDiagram (k : Type u) [Field k] : ℕ ⥤ Scheme.{u} :=
  (positiveStages ⋙ adicDiagram (MvPolynomial.idealOfVars (Option Unit) k)) ⋙ Scheme.Spec

private def iteratedSeriesColimitIso (k : Type u) [Field k] :
    Scheme.Spec.obj (Opposite.op (.of (AdicCompletion (MvPolynomial.idealOfVars (Option Unit) k)
      (MvPolynomial (Option Unit) k)))) ≅ Spec (.of (PowerSeries (PowerSeries k))) :=
  Scheme.Spec.mapIso (iteratedSeriesEquivCompletion k).toCommRingCatIso.op

private def iteratedSeriesCocone (k : Type u) [Field k] : Cocone (bivariateAdicDiagram k) :=
  let c := Scheme.Spec.mapCocone
    ((adicCocone (MvPolynomial.idealOfVars (Option Unit) k)).whisker positiveStages)
  Cocone.mk _ (c.ι ≫ (Functor.const ℕ).map (iteratedSeriesColimitIso k).hom)

private def iteratedSeriesIsColimit (k : Type u) [Field k] :
    IsColimit (iteratedSeriesCocone k) := by
  let I := MvPolynomial.idealOfVars (Option Unit) k
  let e := iteratedSeriesEquivCompletion k
  letI : I.IsMaximal := varIdeal_isMaximal (Option Unit) k
  letI : IsLocalRing (AdicCompletion I (MvPolynomial (Option Unit) k)) := e.isLocalRing
  let c := Scheme.Spec.mapCocone ((adicCocone I).whisker positiveStages)
  have hc : IsColimit c := adicSpecIsColimit I
  exact IsColimit.ofIsoColimit hc (Cocone.ext (iteratedSeriesColimitIso k) fun _ => rfl)

set_option maxHeartbeats 1400000 in
private theorem iteratedSeriesEquivCompletion_outer (k : Type u) [Field k] :
    iteratedSeriesEquivCompletion k (PowerSeries.X : PowerSeries (PowerSeries k)) =
      AdicCompletion.of (MvPolynomial.idealOfVars (Option Unit) k) (MvPolynomial (Option Unit) k)
        (MvPolynomial.X none) := by
  have hh : (MvPowerSeries.optionEquivLeft Unit k).symm PowerSeries.X = MvPowerSeries.X none := by
    apply (MvPowerSeries.optionEquivLeft Unit k).injective
    rw [AlgEquiv.apply_symm_apply, MvPowerSeries.optionEquivLeft_X_none]
  change MvPowerSeries.toAdicCompletion (Option Unit) k
    ((MvPowerSeries.optionEquivLeft Unit k).symm PowerSeries.X) = _
  rw [hh]
  simpa only [MvPolynomial.coe_X] using
    (MvPowerSeries.toAdicCompletion_coe (MvPolynomial.X (R := k) (none : Option Unit)))

set_option maxHeartbeats 1400000 in
private theorem iteratedSeriesEquivCompletion_inner (k : Type u) [Field k] :
    iteratedSeriesEquivCompletion k (PowerSeries.C (PowerSeries.X : PowerSeries k)) =
      AdicCompletion.of (MvPolynomial.idealOfVars (Option Unit) k) (MvPolynomial (Option Unit) k)
        (MvPolynomial.X (some ())) := by
  have hh : (MvPowerSeries.optionEquivLeft Unit k).symm
      (PowerSeries.C (PowerSeries.X : PowerSeries k)) = MvPowerSeries.X (some ()) := by
    apply (MvPowerSeries.optionEquivLeft Unit k).injective
    rw [AlgEquiv.apply_symm_apply, MvPowerSeries.optionEquivLeft_X_some]
    rfl
  change MvPowerSeries.toAdicCompletion (Option Unit) k
    ((MvPowerSeries.optionEquivLeft Unit k).symm (PowerSeries.C (PowerSeries.X : PowerSeries k))) = _
  rw [hh]
  simpa only [MvPolynomial.coe_X] using
    (MvPowerSeries.toAdicCompletion_coe (MvPolynomial.X (R := k) (some () : Option Unit)))

private def bivariateTruncation (k : Type u) [Field k] (n : ℕ) :
    PowerSeries (PowerSeries k) →+*
      MvPolynomial (Option Unit) k ⧸ MvPolynomial.idealOfVars (Option Unit) k ^ (n + 1) :=
  (AdicCompletion.evalₐ (MvPolynomial.idealOfVars (Option Unit) k) (n + 1)).toRingHom.comp
    (iteratedSeriesEquivCompletion k).toRingHom

private theorem iteratedSeriesCocone_leg (k : Type u) [Field k] (n : ℕ) :
    (iteratedSeriesCocone k).ι.app n = Spec.map (CommRingCat.ofHom (bivariateTruncation k n)) := by
  let I := MvPolynomial.idealOfVars (Option Unit) k
  let e := iteratedSeriesEquivCompletion k
  change Spec.map (CommRingCat.ofHom (AdicCompletion.evalₐ I (n + 1)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.toRingHom) = _
  rw [← Spec.map_comp]
  rfl

private theorem bivariateTruncation_outer (k : Type u) [Field k] (n : ℕ) :
    bivariateTruncation k n ((PowerSeries.X : PowerSeries (PowerSeries k)) ^ (n + 1)) = 0 := by
  rw [map_pow]
  change AdicCompletion.evalₐ _ _ (iteratedSeriesEquivCompletion k PowerSeries.X) ^ _ = 0
  rw [iteratedSeriesEquivCompletion_outer, AdicCompletion.evalₐ_of, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  have hm : MvPolynomial.X (none : Option Unit) ∈ MvPolynomial.idealOfVars (Option Unit) k :=
    Ideal.subset_span (Set.mem_range_self none)
  exact Ideal.pow_mem_pow hm _

private theorem bivariateTruncation_inner (k : Type u) [Field k] (n : ℕ) :
    bivariateTruncation k n (PowerSeries.C (PowerSeries.X : PowerSeries k) ^ (n + 1)) = 0 := by
  rw [map_pow]
  change AdicCompletion.evalₐ _ _ (iteratedSeriesEquivCompletion k (PowerSeries.C PowerSeries.X)) ^ _ = 0
  rw [iteratedSeriesEquivCompletion_inner, AdicCompletion.evalₐ_of, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  have hm : MvPolynomial.X (some () : Option Unit) ∈ MvPolynomial.idealOfVars (Option Unit) k :=
    Ideal.subset_span (Set.mem_range_self (some ()))
  exact Ideal.pow_mem_pow hm _

/- Gluing two copies of Y along U separates the two images of any point
outside U. When the special line meets the complement in two closed points,
each thickening lifts to this double with a prescribed choice at each point. -/
private theorem double_inl_ne_inr {Y : Scheme.{u}} (U : Y.Opens) (x y : Y)
    (hx : x ∉ U) :
    (pushout.inl U.ι U.ι) x ≠ (pushout.inr U.ι U.ι) y := by
  intro h
  have hh : colimit.ι (span U.ι U.ι) WalkingSpan.left x =
      colimit.ι (span U.ι U.ι) WalkingSpan.right y := h
  obtain ⟨i, fl, fr, z, hz, _⟩ := ((Scheme.IsLocallyDirected.ι_eq_ι_iff (F := span U.ι U.ι)).mp hh)
  cases i with
  | none =>
    have e : fl = WidePushoutShape.Hom.init WalkingPair.left := Subsingleton.elim _ _
    subst fl
    exact hx (hz ▸ z.2)
  | some i =>
    cases i with
    | left =>
      change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at fr
      nomatch fr
    | right =>
      change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at fl
      nomatch fl

private theorem liftToDouble {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (V W : X.Opens) (hcover : V ⊔ W = ⊤) (hoverlap : V ⊓ W ≤ f ⁻¹ᵁ U) :
    ∃ g : X ⟶ pushout U.ι U.ι,
      V.ι ≫ g = V.ι ≫ f ≫ pushout.inl _ _ ∧
      W.ι ≫ g = W.ι ≫ f ≫ pushout.inr _ _ := by
  let P : Bool → X.Opens := fun b => bif b then W else V
  let cover : X.OpenCover := {
    I₀ := Bool
    X := fun b => (P b).toScheme
    f := fun b => (P b).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, fun b => inferInstanceAs (IsOpenImmersion (P b).ι)⟩
      intro x
      have ht : x ∈ V ⊔ W := by simp [hcover]
      rcases ht with hv | hw
      · exact ⟨false, ⟨x, hv⟩, rfl⟩
      · exact ⟨true, ⟨x, hw⟩, rfl⟩ }
  let side : Bool → (Y ⟶ pushout U.ι U.ι) :=
    fun b => bif b then pushout.inr U.ι U.ι else pushout.inl U.ι U.ι
  let maps (b : Bool) : cover.X b ⟶ pushout U.ι U.ι := (P b).ι ≫ f ≫ side b
  have swap_eq (b c : Bool) (hb : b ≠ c) :
      pullback.fst (cover.f b) (cover.f c) ≫ maps b =
        pullback.snd (cover.f b) (cover.f c) ≫ maps c := by
    let p := pullback.fst (cover.f b) (cover.f c) ≫ (P b).ι
    let q := pullback.snd (cover.f b) (cover.f c) ≫ (P c).ι
    have hpq : p = q := pullback.condition
    have hsubset : Set.range (p ≫ f) ⊆ Set.range U.ι := by
      rintro _ ⟨x, rfl⟩
      have h₁ : p x ∈ P b := (pullback.fst (cover.f b) (cover.f c) x).2
      have h₂ : p x ∈ P c := hpq ▸ (pullback.snd (cover.f b) (cover.f c) x).2
      have hx : p x ∈ V ⊓ W := by
        cases b <;> cases c <;> simp_all [P]
      exact ⟨⟨_, hoverlap hx⟩, rfl⟩
    let z := IsOpenImmersion.lift U.ι (p ≫ f) hsubset
    have hz : z ≫ U.ι = p ≫ f := IsOpenImmersion.lift_fac _ _ _
    change p ≫ f ≫ side b = q ≫ f ≫ side c
    rw [← hpq, ← Category.assoc, ← Category.assoc, ← hz]
    simp only [Category.assoc]
    congr 1
    cases b <;> cases c <;> simp_all [side, pushout.condition]
  have compatible (b c : Bool) :
      pullback.fst (cover.f b) (cover.f c) ≫ maps b =
        pullback.snd (cover.f b) (cover.f c) ≫ maps c := by
    by_cases h : b = c
    · subst c
      simp only [maps, ← Category.assoc]
      rw [show pullback.fst (cover.f b) (cover.f b) ≫ (P b).ι =
        pullback.snd (cover.f b) (cover.f b) ≫ (P b).ι from pullback.condition]
    · exact swap_eq b c h
  exact ⟨cover.glueMorphisms maps compatible, cover.ι_glueMorphisms maps compatible false,
    cover.ι_glueMorphisms maps compatible true⟩

private theorem hom_ext_two_opens {X Y : Scheme.{u}} (V W : X.Opens) (h : V ⊔ W = ⊤)
    {f g : X ⟶ Y} (hV : V.ι ≫ f = V.ι ≫ g) (hW : W.ι ≫ f = W.ι ≫ g) : f = g := by
  let P : Bool → X.Opens := fun b => bif b then W else V
  let cover : X.OpenCover := {
    I₀ := Bool
    X := fun b => (P b).toScheme
    f := fun b => (P b).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, fun b => inferInstanceAs (IsOpenImmersion (P b).ι)⟩
      intro x
      have hx : x ∈ V ⊔ W := by simp [h]
      rcases hx with hv | hw
      · exact ⟨false, ⟨x, hv⟩, rfl⟩
      · exact ⟨true, ⟨x, hw⟩, rfl⟩ }
  apply cover.hom_ext
  intro b
  cases b
  · exact hV
  · exact hW

private theorem liftCoconeToDouble {F : ℕ ⥤ Scheme.{u}} {Y : Scheme.{u}}
    (c : F ⟶ (Functor.const ℕ).obj Y) (U V W : Y.Opens)
    (hcover : ∀ n, c.app n ⁻¹ᵁ (V ⊔ W) = ⊤)
    (hoverlap : ∀ n, c.app n ⁻¹ᵁ (V ⊓ W) ≤ c.app n ⁻¹ᵁ U) :
    ∃ s : Cocone F,
      s.pt = pushout U.ι U.ι ∧
        ∃ e : s.pt ≅ pushout U.ι U.ι,
        ∀ n,
          (c.app n ⁻¹ᵁ V).ι ≫ s.ι.app n ≫ e.hom =
            (c.app n ⁻¹ᵁ V).ι ≫ c.app n ≫ pushout.inl U.ι U.ι ∧
          (c.app n ⁻¹ᵁ W).ι ≫ s.ι.app n ≫ e.hom =
            (c.app n ⁻¹ᵁ W).ι ≫ c.app n ≫ pushout.inr U.ι U.ι := by
  have hc (n : ℕ) : (c.app n ⁻¹ᵁ V) ⊔ (c.app n ⁻¹ᵁ W) = ⊤ := hcover n
  choose g hg₁ hg₂ using fun n => liftToDouble (c.app n) U
    (c.app n ⁻¹ᵁ V) (c.app n ⁻¹ᵁ W) (hc n) (hoverlap n)
  let s : Cocone F := Cocone.mk (pushout U.ι U.ι) {
    app := g
    naturality i j f := by
      change F.map f ≫ g j = g i ≫ 𝟙 _
      rw [Category.comp_id]
      have h : F.map f ≫ c.app j = c.app i := by simpa using c.naturality f
      apply hom_ext_two_opens _ _ (hc i)
      · let e : (c.app i ⁻¹ᵁ V) ≤ F.map f ⁻¹ᵁ (c.app j ⁻¹ᵁ V) := by
          rw [← Scheme.Hom.comp_preimage, h]
        rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι (F.map f) e, Category.assoc,
          hg₁ j, hg₁ i, ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι]
        simp only [Category.assoc, h]
      · let e : (c.app i ⁻¹ᵁ W) ≤ F.map f ⁻¹ᵁ (c.app j ⁻¹ᵁ W) := by
          rw [← Scheme.Hom.comp_preimage, h]
        rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι (F.map f) e, Category.assoc,
          hg₂ j, hg₂ i, ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι]
        simp only [Category.assoc, h] }
  exact ⟨s, rfl, Iso.refl _, fun n => by simpa [s] using And.intro (hg₁ n) (hg₂ n)⟩

private def thickeningLegs {X Y : Scheme.{u}} (j : X ⟶ Y) :
    thickenings j ⟶ (Functor.const ℕ).obj Y where
  app n := (j.ker ^ (n + 1)).subschemeι
  naturality n m f := by
    let powers : ℕ → (Y.IdealSheafData)ᵒᵈ := fun l => OrderDual.toDual (j.ker ^ (l + 1))
    let decreasing : Monotone powers := fun m n h => show j.ker ^ (n + 1) ≤ j.ker ^ (m + 1) from
      pow_le_pow_right_of_le_one' (by simp) (Nat.succ_le_succ h)
    let G := decreasing.functor ⋙ (orderDualEquivalence Y.IdealSheafData).functor ⋙
      Scheme.IdealSheafData.subschemeFunctor Y
    change (G.map f).left ≫ (G.obj m).hom = (G.obj n).hom ≫ 𝟙 Y
    simpa only [Category.comp_id] using (Over.w (G.map f))

private theorem range_thickeningLegs {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j] (n : ℕ) :
    Set.range ((thickeningLegs j).app n) = Set.range j := by
  change Set.range ((j.ker ^ (n + 1)).subschemeι) = _
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ,
    Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq]

private theorem doubleThickenings {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j]
    (U : Y.Opens) (a b : Y) (hca : IsClosed ({a} : Set Y)) (hcb : IsClosed ({b} : Set Y))
    (hne : a ≠ b) (hsub : Set.range j \ (U : Set Y) ⊆ {a, b}) :
    ∃ s : Cocone (thickenings j), ∃ e : s.pt ≅ pushout U.ι U.ι,
      (∀ n, s.ι.app n ≫ e.hom ≫ pushout.desc (𝟙 Y) (𝟙 Y) rfl = (thickeningLegs j).app n) ∧
      ∀ n x,
      (((thickeningLegs j).app n) x ≠ b →
        e.hom (s.ι.app n x) = (pushout.inl U.ι U.ι) (((thickeningLegs j).app n) x)) ∧
      (((thickeningLegs j).app n) x ≠ a →
        e.hom (s.ι.app n x) = (pushout.inr U.ι U.ι) (((thickeningLegs j).app n) x)) := by
  let V : Y.Opens := ⟨({b} : Set Y)ᶜ, hcb.isOpen_compl⟩
  let W : Y.Opens := ⟨({a} : Set Y)ᶜ, hca.isOpen_compl⟩
  let c := thickeningLegs j
  have hcover (n : ℕ) : c.app n ⁻¹ᵁ (V ⊔ W) = ⊤ := by
    apply top_unique
    intro x _
    change c.app n x ≠ b ∨ c.app n x ≠ a
    by_cases h : c.app n x = b
    · exact Or.inr (h ▸ Ne.symm hne)
    · exact Or.inl h
  have hoverlap (n : ℕ) : c.app n ⁻¹ᵁ (V ⊓ W) ≤ c.app n ⁻¹ᵁ U := by
    intro x hx
    change c.app n x ≠ b ∧ c.app n x ≠ a at hx
    change c.app n x ∈ U
    by_contra hm
    have hr : c.app n x ∈ Set.range j := by
      rw [← range_thickeningLegs j n]
      exact ⟨x, rfl⟩
    rcases Set.mem_insert_iff.mp (hsub ⟨hr, hm⟩) with h | h
    · exact hx.2 h
    · exact hx.1 h
  obtain ⟨s, _, e, he⟩ := liftCoconeToDouble c U V W hcover hoverlap
  refine ⟨s, e, ?_, fun n x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · intro n
    apply hom_ext_two_opens (c.app n ⁻¹ᵁ V) (c.app n ⁻¹ᵁ W) (hcover n)
    · let v := (c.app n ⁻¹ᵁ V).ι
      let fold : pushout U.ι U.ι ⟶ Y := pushout.desc (𝟙 Y) (𝟙 Y) rfl
      calc
        v ≫ s.ι.app n ≫ e.hom ≫ fold = (v ≫ s.ι.app n ≫ e.hom) ≫ fold := by simp
        _ = (v ≫ c.app n ≫ pushout.inl U.ι U.ι) ≫ fold := congrArg (· ≫ fold) (he n).1
        _ = v ≫ c.app n ≫ 𝟙 Y := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (v ≫ c.app n ≫ ·) (pushout.inl_desc _ _ _)
        _ = v ≫ c.app n := (Category.assoc _ _ _).symm.trans (Category.comp_id _)
    · let w := (c.app n ⁻¹ᵁ W).ι
      let fold : pushout U.ι U.ι ⟶ Y := pushout.desc (𝟙 Y) (𝟙 Y) rfl
      calc
        w ≫ s.ι.app n ≫ e.hom ≫ fold = (w ≫ s.ι.app n ≫ e.hom) ≫ fold := by simp
        _ = (w ≫ c.app n ≫ pushout.inr U.ι U.ι) ≫ fold := congrArg (· ≫ fold) (he n).2
        _ = w ≫ c.app n ≫ 𝟙 Y := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (w ≫ c.app n ≫ ·) (pushout.inr_desc _ _ _)
        _ = w ≫ c.app n := (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  · exact congrArg (fun g : (c.app n ⁻¹ᵁ V).toScheme ⟶ _ => g ⟨x, hx⟩) (he n).1
  · exact congrArg (fun g : (c.app n ⁻¹ᵁ W).toScheme ⟶ _ => g ⟨x, hx⟩) (he n).2

private def symmetricPowerOne {S : Scheme.{u}} (C : Over S) : SymmetricPower C 1 where
  scheme := C
  quotient := Pi.π (fun _ : Fin 1 => C) 0
  invariant σ := by simp [permute, Subsingleton.elim (σ 0) 0]
  universal T f _ := by
    let π : cartesianPower C 1 ⟶ C := Pi.π (fun _ : Fin 1 => C) 0
    let ι : C ⟶ cartesianPower C 1 := Pi.lift (fun _ : Fin 1 => 𝟙 C)
    have hιπ : ι ≫ π = 𝟙 C := Pi.lift_π _ _
    have hπι : π ≫ ι = 𝟙 (cartesianPower C 1) := by
      apply Pi.hom_ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [Category.assoc, hιπ, π]
    refine ⟨ι ≫ f, ?_, ?_⟩
    · change π ≫ ι ≫ f = f
      rw [← Category.assoc, hπι, Category.id_comp]
    · intro g hg
      change π ≫ g = f at hg
      rw [← hg, ← Category.assoc, hιπ, Category.id_comp]

private abbrev polyGrading (k : Type u) [Field k] (ι : Type v) :=
  MvPolynomial.homogeneousSubmodule ι k

private instance (k : Type u) [Field k] (ι : Type v) : GradedAlgebra (polyGrading k ι) :=
  MvPolynomial.gradedAlgebra

private abbrev coordAway (k : Type u) [Field k] {ι : Type v} (i : ι) :=
  Away (polyGrading k ι) (MvPolynomial.X i)

private theorem coord_mem (k : Type u) [Field k] {ι : Type v} (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι k) ∈ polyGrading k ι 1 :=
  MvPolynomial.isHomogeneous_X k i

private def projConstants (k : Type u) [Field k] (ι : Type v) : k →+* polyGrading k ι 0 :=
  (GradedRing.projZeroRingHom' (polyGrading k ι)).comp MvPolynomial.C

private theorem projConstants_apply (k : Type u) [Field k] (ι : Type v) (a : k) :
    (projConstants k ι a : MvPolynomial ι k) = MvPolynomial.C a := by
  exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (polyGrading k ι)
    ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C ι a⟩)

private theorem projConstants_surj (k : Type u) [Field k] (ι : Type v) :
    Function.Surjective (projConstants k ι) := by
  intro p
  refine ⟨MvPolynomial.coeff 0 p.1, Subtype.ext ?_⟩
  rw [projConstants_apply]
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr p.2)).symm

private def coordRatio (k : Type u) [Field k] {ι : Type v} (i j : ι) : coordAway k i :=
  Away.mk _ (coord_mem k i) 1 (MvPolynomial.X j) (by simpa using coord_mem k j)

private theorem coordRatio_self (k : Type u) [Field k] {ι : Type v} (i : ι) :
    coordRatio k i i = 1 := by
  apply (ext_iff_val _ _).2
  simp [coordRatio, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff]

private def coordFromPoly (k : Type u) [Field k] {ι : Type v} (i : ι) :
    MvPolynomial { j : ι // j ≠ i } k →+* coordAway k i :=
  MvPolynomial.eval₂Hom ((algebraMap (polyGrading k ι 0) _).comp (projConstants k ι))
    (fun j => coordRatio k i j.1)

private def coordEval (k : Type u) [Field k] {ι : Type v} [DecidableEq ι] (i : ι) :
    MvPolynomial ι k →+* MvPolynomial { j : ι // j ≠ i } k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j =>
    if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩)

private def coordToPoly (k : Type u) [Field k] {ι : Type v} [DecidableEq ι] (i : ι) :
    coordAway k i →+* MvPolynomial { j : ι // j ≠ i } k :=
  (Localization.awayLift (coordEval k i) (MvPolynomial.X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [coordEval]⟩)).comp (algebraMap _ _)

private theorem coordToPoly_mk (k : Type u) [Field k] {ι : Type v} [DecidableEq ι]
    (i : ι) (n : ℕ) (p : MvPolynomial ι k) (hp : p ∈ polyGrading k ι (n • 1)) :
    coordToPoly k i (Away.mk _ (coord_mem k i) n p hp) = coordEval k i p := by
  change Localization.awayLift (coordEval k i) (MvPolynomial.X i)
    (isUnit_iff_exists_inv.mpr ⟨(1 : MvPolynomial { j : ι // j ≠ i } k),
      by simp [coordEval]⟩) (Away.mk _ (coord_mem k i) n p hp).val = _
  rw [Away.val_mk, Localization.awayLift_mk (coordEval k i) (MvPolynomial.X i) p 1 (by simp [coordEval])]
  simp

private theorem coordToPoly_const (k : Type u) [Field k] {ι : Type v} [DecidableEq ι]
    (i : ι) (a : k) :
    coordToPoly k i (algebraMap (polyGrading k ι 0) (coordAway k i)
      (projConstants k ι a)) = MvPolynomial.C a := by
  change coordToPoly k i
    (Away.mk _ (coord_mem k i) 0 (projConstants k ι a).1 _) = _
  calc
    _ = coordEval k i (projConstants k ι a).1 := coordToPoly_mk k i 0 _ _
    _ = _ := by simp [projConstants_apply, coordEval]

private theorem coordToPoly_fromPoly (k : Type u) [Field k] {ι : Type v}
    [DecidableEq ι] (i : ι) :
    (coordToPoly k i).comp (coordFromPoly k i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, coordFromPoly, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    exact coordToPoly_const k i a
  · intro j
    simp [coordFromPoly, coordRatio, coordToPoly_mk, coordEval, j.2]

set_option maxHeartbeats 1000000 in
private theorem coordGenerators (k : Type u) [Field k] (ι : Type v) :
    Algebra.adjoin (polyGrading k ι 0) (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)) = ⊤ := by
  let A := Algebra.adjoin (polyGrading k ι 0) (Set.range (MvPolynomial.X : ι → MvPolynomial ι k))
  let S : Subalgebra k (MvPolynomial ι k) :=
    { A.toSubring with
      algebraMap_mem' := fun a => by
        change MvPolynomial.C a ∈ A
        rw [← projConstants_apply k ι a]
        exact A.algebraMap_mem (projConstants k ι a) }
  have h : Algebra.adjoin k (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)) ≤ S :=
    Algebra.adjoin_le (by
      rintro _ ⟨j, rfl⟩
      exact Algebra.subset_adjoin ⟨j, rfl⟩)
  rw [MvPolynomial.adjoin_range_X, top_le_iff] at h
  apply top_le_iff.mp
  intro p _
  change p ∈ S
  rw [h]
  trivial

private theorem coordMonomial (k : Type u) [Field k] {ι : Type v} [Fintype ι]
    (i : ι) (a : ℕ) (e : ι → ℕ) (he : ∑ j, e j • (1 : ℕ) = a • (1 : ℕ)) :
    Away.mk _ (coord_mem k i) a (∏ j, MvPolynomial.X j ^ e j)
      (he ▸ SetLike.prod_pow_mem_graded _ _ _ _ (fun j _ => coord_mem k j)) =
    ∏ j, coordRatio k i j ^ e j := by
  apply (ext_iff_val _ _).2
  simp only [Away.val_mk, val_mul, val_pow, coordRatio,
    Localization.mk_pow, Localization.mk_prod]
  -- The homomorphism val preserves the product.
  change _ = (algebraMap (coordAway k i) _) _
  simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_pow, Localization.mk_prod]
  congr 1
  apply Subtype.ext
  simpa [pow_one, Finset.prod_pow_eq_pow_sum] using
    congrArg (fun n : ℕ => (MvPolynomial.X i : MvPolynomial ι k) ^ n) he.symm

private theorem coordFromPoly_surj (k : Type u) [Field k] {ι : Type v} [Fintype ι]
    (i : ι) : Function.Surjective (coordFromPoly k i) := by
  classical
  let f := coordFromPoly k i
  let R : Subalgebra (polyGrading k ι 0) (coordAway k i) :=
    { f.range with
      algebraMap_mem' := fun c => by
        obtain ⟨a, rfl⟩ := projConstants_surj k ι c
        exact ⟨MvPolynomial.C a, by simp [f, coordFromPoly]⟩ }
  have hr (j : ι) : coordRatio k i j ∈ R := by
    by_cases hj : j = i
    · subst j
      rw [coordRatio_self]
      exact R.one_mem
    · exact ⟨MvPolynomial.X ⟨j, hj⟩, by simp [f, coordFromPoly]⟩
  let s : Set (coordAway k i) :=
    { Away.mk _ (coord_mem k i) a (∏ j, MvPolynomial.X j ^ e j)
      (he ▸ SetLike.prod_pow_mem_graded _ _ _ _ (fun j _ => coord_mem k j)) |
          (a : ℕ) (e : ι → ℕ) (he : ∑ j, e j • (1 : ℕ) = a • (1 : ℕ))
          (_ : ∀ j, e j ≤ 1) }
  have hs : Algebra.adjoin (polyGrading k ι 0) s ≤ R := Algebra.adjoin_le
    (by
      rintro _ ⟨a, e, he, hle, rfl⟩
      rw [coordMonomial k i a e he]
      exact R.prod_mem (fun j _ => R.pow_mem (hr j) (e j)))
  have ht : Algebra.adjoin (polyGrading k ι 0) s = ⊤ :=
    Away.adjoin_mk_prod_pow_eq_top (coord_mem k i) ι MvPolynomial.X
      (coordGenerators k ι) (fun _ => 1) (coord_mem k)
  intro p
  exact show p ∈ R from hs (by simp [ht])

private def coordEquiv (k : Type u) [Field k] {ι : Type v} [DecidableEq ι] [Fintype ι]
    (i : ι) : MvPolynomial { j : ι // j ≠ i } k ≃+* coordAway k i :=
  RingEquiv.ofBijective (coordFromPoly k i)
    ⟨Function.LeftInverse.injective (g := coordToPoly k i) (fun a =>
      DFunLike.congr_fun (coordToPoly_fromPoly k i) a), coordFromPoly_surj k i⟩

private theorem coord_cover_eq_top (k : Type u) [Field k] (d : ℕ) :
    (⨆ i : Fin (d + 1),
      Proj.basicOpen (polyGrading k (Fin (d + 1))) (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ MvPolynomial.X
    (fun i => ⟨1, coord_mem k i⟩) (coordGenerators k _)

private def coordCover (k : Type u) [Field k] (d : ℕ) :
    (projectiveSpace k d).left.AffineOpenCover where
  I₀ := Fin (d + 1)
  X i := .of (coordAway k i)
  f i := Proj.awayι _ (MvPolynomial.X i) (coord_mem k i) Nat.zero_lt_one
  map_prop := by
    intro i
    exact IsOpenImmersion.comp
      (Proj.basicOpenIsoSpec _ (MvPolynomial.X i) (coord_mem k i) Nat.zero_lt_one).inv
      (Proj.basicOpen (polyGrading k (Fin (d + 1))) (MvPolynomial.X i)).ι
  idx x := (TopologicalSpace.Opens.mem_iSup.mp ((coord_cover_eq_top k d).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (Proj.awayι _ _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (TopologicalSpace.Opens.mem_iSup.mp
      ((coord_cover_eq_top k d).ge (Set.mem_univ x))).choose_spec

private theorem projectiveSpace_reduced (k : Type u) [Field k] (d : ℕ) :
    IsReduced (projectiveSpace k d).left := by
  classical
  apply (IsReduced.iff_of_openCover _ (coordCover k d).openCover).2
  intro i
  change Fin (d + 1) at i
  change IsReduced (Spec (.of (coordAway k (i : Fin (d + 1)))))
  letI : _root_.IsReduced (coordAway k (i : Fin (d + 1))) :=
    isReduced_of_injective (coordEquiv k i).symm.toRingHom (coordEquiv k i).symm.injective
  infer_instance

private def projectiveGeneric (k : Type u) [Field k] (d : ℕ) :
    ProjectiveSpectrum (polyGrading k (Fin (d + 1))) where
  asHomogeneousIdeal := ⊥
  isPrime := by simpa using (Ideal.isPrime_bot : (⊥ : Ideal (MvPolynomial (Fin (d + 1)) k)).IsPrime)
  not_irrelevant_le := by
    intro h
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem _
      Nat.zero_lt_one (coord_mem k (0 : Fin (d + 1))))
    apply MvPolynomial.X_ne_zero (R := k) (0 : Fin (d + 1))
    change MvPolynomial.X (0 : Fin (d + 1)) ∈
      (⊥ : HomogeneousIdeal (polyGrading k (Fin (d + 1)))).toIdeal at hx
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hx
    exact hx

private theorem projectiveSpace_integral (k : Type u) [Field k] (d : ℕ) :
    IsIntegral (projectiveSpace k d).left := by
  letI : IsReduced (projectiveSpace k d).left := projectiveSpace_reduced k d
  let g := projectiveGeneric k d
  have hg : IsGenericPoint g (Set.univ : Set ((projectiveSpace k d).left)) := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure _ g y).mp
      (show g.asHomogeneousIdeal ≤ y.asHomogeneousIdeal from bot_le)
  letI := (irreducibleSpace_def (projectiveSpace k d).left).2 hg.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem mvPolynomial_standardSmooth (k : Type u) [Field k] (ι : Type v)
    [Finite ι] : (MvPolynomial.C : k →+* MvPolynomial ι k).IsStandardSmoothOfRelativeDimension
      (Nat.card ι) := by
  rw [show (MvPolynomial.C : k →+* MvPolynomial ι k) = algebraMap k _ from rfl,
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let Q : Algebra.PreSubmersivePresentation k (MvPolynomial ι k) ι PEmpty.{1} :=
    { toGenerators := Algebra.Generators.mvPolynomial k ι
      relation := PEmpty.elim
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_mvPolynomial]
        simp
      map := PEmpty.elim
      map_inj := by intro i; exact i.elim }
  let P : Algebra.SubmersivePresentation k (MvPolynomial ι k) ι PEmpty.{1} :=
    ⟨Q, by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
        map_one]
      exact isUnit_one⟩
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

private theorem projectiveLine_smooth (k : Type u) [Field k] :
    SmoothOfRelativeDimension 1 (projectiveSpace k 1).hom := by
  classical
  have hchart (i : Fin 2) : SmoothOfRelativeDimension 1
      (Proj.awayι _ (MvPolynomial.X i) (coord_mem k i) Nat.zero_lt_one ≫
        (projectiveSpace k 1).hom) := by
    change SmoothOfRelativeDimension 1
      (Proj.awayι _ (MvPolynomial.X i) (coord_mem k i) Nat.zero_lt_one ≫
        Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom _))
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    have hd : Nat.card { j : Fin 2 // j ≠ i } = 1 := by
      change Nat.card { j : Fin 2 // j ≠ (i : Fin 2) } = 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = (i : Fin 2)), Fintype.card_subtype_eq]
      decide
    have h := mvPolynomial_standardSmooth k { j : Fin 2 // j ≠ i }
    rw [hd] at h
    have hh := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (coordEquiv k i)).comp h
    change RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap (polyGrading k (Fin 2) 0) (coordAway k i)).comp (projConstants k (Fin 2)))
    change RingHom.IsStandardSmoothOfRelativeDimension (0 + 1)
      ((coordFromPoly k i).comp MvPolynomial.C) at hh
    have heq : (coordFromPoly k i).comp MvPolynomial.C =
        (algebraMap (polyGrading k (Fin 2) 0) (coordAway k i)).comp (projConstants k (Fin 2)) := by
      apply RingHom.ext
      intro a
      simp [coordFromPoly]
    rw [← heq]
    simpa only [zero_add] using hh
  letI (i : (coordCover k 1).openCover.I₀) : IsAffine ((coordCover k 1).openCover.X i) :=
    inferInstanceAs (IsAffine (Spec (.of (coordAway k (i : Fin 2)))))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension.{u} 1)
    (f := (projectiveSpace k 1).hom) (coordCover k 1).openCover ?_
  intro i
  exact HasRingHomProperty.appTop (P := @SmoothOfRelativeDimension.{u} 1) _ (hchart i)

private def coordOrigin (k : Type u) [Field k] {ι : Type v} [DecidableEq ι] [Fintype ι]
    (i : ι) : coordAway k i →+* k :=
  (MvPolynomial.eval (fun _ => 0)).comp (coordEquiv k i).symm.toRingHom

private theorem coordOrigin_constants (k : Type u) [Field k] {ι : Type v}
    [DecidableEq ι] [Fintype ι] (i : ι) :
    (coordOrigin k i).comp
      ((algebraMap (polyGrading k ι 0) (coordAway k i)).comp (projConstants k ι)) =
      RingHom.id k := by
  apply RingHom.ext
  intro a
  have h : coordEquiv k i (MvPolynomial.C a) =
      algebraMap (polyGrading k ι 0) (coordAway k i) (projConstants k ι a) := by
    change coordFromPoly k i (MvPolynomial.C a) = _
    simp [coordFromPoly]
  change MvPolynomial.eval (fun _ => 0)
    ((coordEquiv k i).symm (algebraMap (polyGrading k ι 0) _ (projConstants k ι a))) = a
  rw [← h, RingEquiv.symm_apply_apply, MvPolynomial.eval_C]

private def projectiveLine_zero (k : Type u) [Field k] :
    Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveSpace k 1 :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (coordOrigin k (0 : Fin 2))) ≫
      Proj.awayι _ (MvPolynomial.X (0 : Fin 2)) (coord_mem k 0) Nat.zero_lt_one) (by
    change (_ ≫ _) ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom _) = _
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
      ← Spec.map_comp, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (by
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp]
      exact coordOrigin_constants k (0 : Fin 2)))

private def lastCoordValue (k : Type u) [Field k] : Fin 3 → MvPolynomial (Fin 2) k :=
  Fin.lastCases (motive := fun _ => MvPolynomial (Fin 2) k) 0 MvPolynomial.X

private def dropLastCoord (k : Type u) [Field k] :
    polyGrading k (Fin 3) →+*ᵍ polyGrading k (Fin 2) where
  __ := (MvPolynomial.aeval (lastCoordValue k)).toRingHom
  map_mem := by
    intro n p hp
    have hp' : p.IsHomogeneous n := hp
    have h (i : Fin 3) :
        (lastCoordValue k i).IsHomogeneous 1 := by
      fin_cases i
      · exact MvPolynomial.isHomogeneous_X k (0 : Fin 2)
      · exact MvPolynomial.isHomogeneous_X k (1 : Fin 2)
      · exact MvPolynomial.isHomogeneous_zero (Fin 2) k 1
    change ((MvPolynomial.aeval (lastCoordValue k)) p).IsHomogeneous n
    simpa only [one_mul] using hp'.aeval (lastCoordValue k) h

private theorem dropLastCoord_rename (k : Type u) [Field k] (p : MvPolynomial (Fin 2) k) :
    dropLastCoord k (MvPolynomial.rename Fin.castSucc p) = p := by
  let f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval (lastCoordValue k)
  have h : f.comp (MvPolynomial.rename Fin.castSucc) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, lastCoordValue]
  exact DFunLike.congr_fun h p

private theorem dropLastCoord_homogeneous_surj (k : Type u) [Field k] (n : ℕ)
    (p : MvPolynomial (Fin 2) k) (hp : p ∈ polyGrading k (Fin 2) n) :
    ∃ q ∈ polyGrading k (Fin 3) n, dropLastCoord k q = p :=
  ⟨MvPolynomial.rename Fin.castSucc p, MvPolynomial.IsHomogeneous.rename_isHomogeneous hp,
    dropLastCoord_rename k p⟩

private theorem dropLastCoord_irrelevant (k : Type u) [Field k] :
    (polyGrading k (Fin 2))₊ ≤ (polyGrading k (Fin 3))₊.map (dropLastCoord k) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn p hp
  obtain ⟨q, hq, rfl⟩ := dropLastCoord_homogeneous_surj k n p hp
  exact Ideal.mem_map_of_mem (dropLastCoord k).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hn hq)

private def projectiveLineInPlane (k : Type u) [Field k] :
    (projectiveSpace k 1).left ⟶ (projectiveSpace k 2).left :=
  Proj.map (dropLastCoord k) (dropLastCoord_irrelevant k)

private theorem dropLastCoord_away_surjective (k : Type u) [Field k]
    {s : MvPolynomial (Fin 3) k} {n : ℕ} (hs : s ∈ polyGrading k (Fin 3) n) :
    Function.Surjective (Away.map (dropLastCoord k) s) := by
  intro x
  obtain ⟨m, p, hp, rfl⟩ := x.mk_surjective _ ((dropLastCoord k).2 hs)
  obtain ⟨q, hq, rfl⟩ := dropLastCoord_homogeneous_surj k (m • n) p hp
  exact ⟨Away.mk _ hs m q hq, Away.map_mk (dropLastCoord k) s hs m q hq⟩

private theorem projectiveLineInPlane_closed (k : Type u) [Field k] :
    IsClosedImmersion (projectiveLineInPlane k) := by
  let 𝒜 := polyGrading k (Fin 3)
  let ℬ := polyGrading k (Fin 2)
  let f := dropLastCoord k
  let hf := dropLastCoord_irrelevant k
  change IsClosedImmersion (Proj.map f hf)
  let U (i : Σ n : PNat, 𝒜 n) := Proj.basicOpen 𝒜 i.2
  have hU : iSup U = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    classical
    intro z hz
    rw [← DirectSum.sum_support_decompose 𝒜 z]
    refine Ideal.sum_mem _ fun n hn => if hn0 : n = 0 then ?_ else
      Ideal.subset_span ⟨⟨⟨n, Nat.pos_iff_ne_zero.mpr hn0⟩, _⟩, rfl⟩
    convert Ideal.zero_mem _
    subst n
    exact hz
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) U hU).2
  intro i
  let s : MvPolynomial (Fin 3) k := i.2
  have hs : s ∈ 𝒜 i.1 := i.2.2
  have hi : 0 < (i.1 : ℕ) := i.1.2
  let V := Proj.basicOpen ℬ (f s)
  let e := Proj.basicOpenIsoSpec 𝒜 s hs hi
  let e' := Proj.basicOpenIsoSpec ℬ (f s) (f.2 hs) hi
  have hV : V ≤ Proj.map f hf ⁻¹ᵁ U i := by
    change V ≤ Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 s
    rw [Proj.map_preimage_basicOpen]
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  change IsClosedImmersion ((Proj.map f hf).resLE (U i) V hV)
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e'.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ e.hom]
  have h : (e'.inv ≫ (Proj.map f hf).resLE (U i) V le_rfl) ≫ e.hom =
      Spec.map (CommRingCat.ofHom (Away.map f s)) := by
    apply (cancel_mono (Proj.awayι 𝒜 s hs hi)).mp
    conv_lhs =>
      rw [Category.assoc, Category.assoc]
      change e'.inv ≫ (Proj.map f hf).resLE (U i) V hV ≫ e.hom ≫ e.inv ≫ (U i).ι
      rw [Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc]
    exact Proj.awayι_comp_map f hf hi s hs
  rw [h]
  exact IsClosedImmersion.spec_of_surjective _ (dropLastCoord_away_surjective k hs)

private def projectiveLineInPlaneOver (k : Type u) [Field k] :
    projectiveSpace k 1 ⟶ projectiveSpace k 2 :=
  Over.homMk (projectiveLineInPlane k) (by
    let 𝒜 := polyGrading k (Fin 3)
    let ℬ := polyGrading k (Fin 2)
    let f := dropLastCoord k
    let hf := dropLastCoord_irrelevant k
    let c (ι : Type) := CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (polyGrading k ι)).comp MvPolynomial.C : k →+* _)
    change Proj.map f hf ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (c (Fin 3)) =
      Proj.toSpecZero ℬ ≫ Spec.map (c (Fin 2))
    refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun i => ?_
    let s : MvPolynomial (Fin 3) k := i.2
    have hs : s ∈ 𝒜 i.1 := i.2.2
    have hi : 0 < (i.1 : ℕ) := i.1.2
    change Proj.awayι ℬ (f s) (f.2 hs) hi ≫ _ =
      Proj.awayι ℬ (f s) (f.2 hs) hi ≫ _
    rw [Proj.awayι_comp_map_assoc f hf hi s hs]
    rw [Proj.awayι_toSpecZero_assoc 𝒜 s hs hi,
      Proj.awayι_toSpecZero_assoc ℬ (f s) (f.2 hs) hi]
    simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have hC (ι : Type) : ((GradedRing.projZeroRingHom' (polyGrading k ι)).comp
        MvPolynomial.C a : MvPolynomial ι k) = MvPolynomial.C a :=
      congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (polyGrading k ι)
        ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C ι a⟩)
    change Away.map f s
        (fromZeroRingHom 𝒜 _ ((GradedRing.projZeroRingHom' 𝒜).comp MvPolynomial.C a)) =
      fromZeroRingHom ℬ _ ((GradedRing.projZeroRingHom' ℬ).comp MvPolynomial.C a)
    apply (HomogeneousLocalization.ext_iff_val _ _).2
    change val (HomogeneousLocalization.map f _ (HomogeneousLocalization.mk _)) =
      val (HomogeneousLocalization.mk _)
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk]
    congr 1
    · change f (↑(((GradedRing.projZeroRingHom' 𝒜).comp MvPolynomial.C) a)) =
        ↑(((GradedRing.projZeroRingHom' ℬ).comp MvPolynomial.C) a)
      rw [hC (Fin 3), hC (Fin 2)]
      exact MvPolynomial.aeval_C (lastCoordValue k) a
    · apply Subtype.ext
      exact map_one f)

section

open scoped Polynomial
open Polynomial

private abbrev branchRing (k : Type u) [Field k] :=
  PowerSeries k ⊗[k] PowerSeries k

private def orderedFirst (k : Type u) [Field k] : (PowerSeries k)[X] →+* branchRing k :=
  Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight (R := k)).toRingHom
    ((PowerSeries.X : PowerSeries k) ⊗ₜ[k] (1 : PowerSeries k))

private def orderedSecond (k : Type u) [Field k] : (PowerSeries k)[X] →+* branchRing k :=
  Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeft (R := k) (S := k)).toRingHom
    ((1 : PowerSeries k) ⊗ₜ[k] (PowerSeries.X : PowerSeries k))

private def branchEvaluation (k : Type u) [Field k] (a slope : k) :
    (PowerSeries k)[X] →+* PowerSeries k :=
  Polynomial.evalRingHom (PowerSeries.C a + PowerSeries.C slope * PowerSeries.X)

private def closedEvaluation (k : Type u) [Field k] (a : k) :
    (PowerSeries k)[X] →+* k :=
  Polynomial.eval₂RingHom PowerSeries.constantCoeff a

private theorem closedEvaluation_branchEvaluation (k : Type u) [Field k] (a slope : k) :
    PowerSeries.constantCoeff.comp (branchEvaluation k a slope) = closedEvaluation k a := by
  apply Polynomial.ringHom_ext
  · intro b
    simp [branchEvaluation, closedEvaluation]
  · simp [branchEvaluation, closedEvaluation]

private theorem comp_linear_injective {k : Type u} [Field k] (a c : k) (hc : c ≠ 0) :
    Function.Injective (Polynomial.compRingHom (C a + C c * X)) := by
  let f : k[X] →+* k[X] := Polynomial.compRingHom (C a + C c * X)
  let g : k[X] →+* k[X] := Polynomial.compRingHom (C c⁻¹ * (X - C a))
  have h : g.comp f = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      simp [f, g]
    · simp only [RingHom.comp_apply, RingHom.id_apply, f, g, Polynomial.coe_compRingHom_apply, X_comp]
      change (C a + C c * X).comp (C c⁻¹ * (X - C a)) = X
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
      ring
  exact Function.LeftInverse.injective fun x => DFunLike.congr_fun h x

/- The relation s = a + c t also reads t = b + s / c. Tensoring two
Laurent series fields over the polynomial ring with these coordinate
changes gives one prime inducing both evaluation kernels. -/
private theorem orderedBranchPrime (k : Type u) [Field k] (a b c : k) (hc : c ≠ 0)
    (hab : a + c * b = 0) :
    ∃ z : PrimeSpectrum (branchRing k),
      (PrimeSpectrum.comap (orderedFirst k) z).asIdeal = RingHom.ker (branchEvaluation k a c) ∧
      (PrimeSpectrum.comap (orderedSecond k) z).asIdeal =
        RingHom.ker (branchEvaluation k b c⁻¹) := by
  let A := PowerSeries k
  let F := FractionRing A
  let L := ULift.{0} F
  let inc : A →+* F := algebraMap A F
  let inc' : A →+* L := ULift.ringEquiv.symm.toRingHom.comp inc
  let pol : k[X] →+* A := Polynomial.coeToPowerSeries.ringHom
  let pol' : k[X] →+* A := pol.comp (Polynomial.compRingHom (C a + C c * X))
  letI : Algebra k[X] F := (inc.comp pol).toAlgebra
  letI : Algebra k[X] L := (inc'.comp pol').toAlgebra
  letI : Module k[X] F := Algebra.toModule
  letI : Module k[X] L := Algebra.toModule
  have hinj : Function.Injective inc := IsFractionRing.injective A F
  have hinj' : Function.Injective inc' := ULift.ringEquiv.symm.injective.comp hinj
  have hpol : Function.Injective pol := Polynomial.coe_injective k
  letI : Nontrivial (F ⊗[k[X]] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k[X] F L
      (hinj.comp hpol) (hinj'.comp (hpol.comp (comp_linear_injective a c hc)))
  let B := F ⊗[k[X]] L
  let fl : F →+* B := Algebra.TensorProduct.includeLeftRingHom
  let fr : L →+* B := (Algebra.TensorProduct.includeRight (R := k[X])).toRingHom
  have hbalance (p : k[X]) : fl (inc (pol p)) = fr (inc' (pol' p)) :=
    DFunLike.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap p
  have hpolC (r : k) : pol (C r) = PowerSeries.C r := Polynomial.coe_C r
  have hpolX : pol X = PowerSeries.X := Polynomial.coe_X
  have hpol'C (r : k) : pol' (C r) = PowerSeries.C r := by
    change pol ((C r).comp _) = _
    rw [C_comp, hpolC]
  have hpol'X : pol' X = PowerSeries.C a + PowerSeries.C c * PowerSeries.X := by
    change pol (X.comp _) = _
    rw [X_comp, map_add, map_mul, hpolC, hpolC, hpolX]
  let FA : A →ₐ[k] B :=
    { toRingHom := fl.comp inc
      commutes' := fun _ => rfl }
  let FB : A →ₐ[k] B :=
    { toRingHom := fr.comp inc'
      commutes' := fun r => by
        change fr (inc' (PowerSeries.C r)) = fl (inc (PowerSeries.C r))
        simpa only [hpolC, hpol'C] using (hbalance (C r)).symm }
  let φ : branchRing k →ₐ[k] B := Algebra.TensorProduct.lift FA FB (fun _ _ => Commute.all _ _)
  have hX : FA PowerSeries.X = FB (PowerSeries.C a + PowerSeries.C c * PowerSeries.X) := by
    change fl (inc _) = fr (inc' _)
    simpa only [hpolX, hpol'X] using hbalance (X : k[X])
  have hC (r : k) : FA (PowerSeries.C r) = FB (PowerSeries.C r) :=
    (FA.commutes r).trans (FB.commutes r).symm
  have hX' : FB PowerSeries.X = FA (PowerSeries.C b + PowerSeries.C c⁻¹ * PowerSeries.X) := by
    rw [map_add, map_mul, hX, map_add, map_mul, hC b, hC c⁻¹]
    simp only [← map_mul, ← map_add]
    apply congrArg FB
    symm
    have h : b + c⁻¹ * a = 0 := by
      have h := congrArg (c⁻¹ * ·) hab
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, mul_zero] at h
      rwa [add_comm]
    calc
      _ = PowerSeries.C (b + c⁻¹ * a) +
          (PowerSeries.C (c⁻¹ * c)) * PowerSeries.X := by simp only [map_add, map_mul]; ring
      _ = PowerSeries.X := by simp [h, hc]
  have h₁ : φ.toRingHom.comp (orderedFirst k) =
      FB.toRingHom.comp (branchEvaluation k a c) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [φ, orderedFirst, branchEvaluation, Algebra.TensorProduct.lift_tmul]
    · simpa [φ, orderedFirst, branchEvaluation, Algebra.TensorProduct.lift_tmul] using hX
  have h₂ : φ.toRingHom.comp (orderedSecond k) =
      FA.toRingHom.comp (branchEvaluation k b c⁻¹) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [φ, orderedSecond, branchEvaluation, Algebra.TensorProduct.lift_tmul]
    · simpa [φ, orderedSecond, branchEvaluation, Algebra.TensorProduct.lift_tmul] using hX'
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  letI := hM
  let p : B →+* B ⧸ M := Ideal.Quotient.mk M
  have hf : Function.Injective (p.comp FA.toRingHom) := (p.comp fl).injective.comp hinj
  have hg : Function.Injective (p.comp FB.toRingHom) := (p.comp fr).injective.comp hinj'
  refine ⟨PrimeSpectrum.comap φ.toRingHom ⟨M, hM.isPrime⟩, ?_, ?_⟩
  · ext x
    change φ (orderedFirst k x) ∈ M ↔ branchEvaluation k a c x = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change p ((φ.toRingHom.comp (orderedFirst k)) x) = 0 ↔ _
    rw [h₁]
    exact map_eq_zero_iff _ hg
  · ext x
    change φ (orderedSecond k x) ∈ M ↔ branchEvaluation k b c⁻¹ x = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change p ((φ.toRingHom.comp (orderedSecond k)) x) = 0 ↔ _
    rw [h₂]
    exact map_eq_zero_iff _ hf

private theorem branchSpecializes (k : Type u) [Field k] (a slope : k)
    (z : PrimeSpectrum (PowerSeries k)[X]) (hz : z.asIdeal = RingHom.ker (branchEvaluation k a slope)) :
    z ⤳ PrimeSpectrum.comap (closedEvaluation k a) (⊥ : PrimeSpectrum k) := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  change z.asIdeal ≤ _
  rw [hz]
  intro x hx
  change branchEvaluation k a slope x = 0 at hx
  change closedEvaluation k a x ∈ (⊥ : Ideal k)
  rw [← closedEvaluation_branchEvaluation k a slope, RingHom.comp_apply, hx, map_zero]
  exact Ideal.zero_mem _

private theorem orderedLineFactorization {k : Type*} [CommRing k]
    (a b slope s t : k) (h : a + slope * b = 0) :
    (s - a - slope * t) * (t - a - slope * s) =
      (1 + slope)^2 * (s * t) - slope * (s + t - a) * (s + t - b) := by
  linear_combination (a - (s + t)) * h

private theorem orderedFirst_in_conic (k : Type u) [Field k] (a b c : k) (hab : a + c * b = 0)
    (z : PrimeSpectrum (branchRing k))
    (hz : (PrimeSpectrum.comap (orderedFirst k) z).asIdeal =
      RingHom.ker (branchEvaluation k a c)) :
    let A := PowerSeries k
    let s := (PowerSeries.X : A) ⊗ₜ[k] (1 : A)
    let t := (1 : A) ⊗ₜ[k] (PowerSeries.X : A)
    let ι := algebraMap k (branchRing k)
    (1 + ι c)^2 * (s * t) - ι c * (s + t - ι a) * (s + t - ι b) ∈ z.asIdeal := by
  dsimp only
  have e (r : k) : orderedFirst k (C (PowerSeries.C r)) = algebraMap k (branchRing k) r := by
    simpa [orderedFirst] using (Algebra.TensorProduct.includeRight
      (R := k) (A := PowerSeries k) (B := PowerSeries k)).commutes r
  have hlin : X - C (PowerSeries.C a) - C (PowerSeries.C c) * C PowerSeries.X ∈
      (PrimeSpectrum.comap (orderedFirst k) z).asIdeal := by
    rw [hz, RingHom.mem_ker]
    simp [branchEvaluation]
  change orderedFirst k _ ∈ z.asIdeal at hlin
  simp only [map_sub, map_mul, e] at hlin
  rw [show orderedFirst k X = (PowerSeries.X : PowerSeries k) ⊗ₜ[k] (1 : PowerSeries k) by
      simp [orderedFirst],
    show orderedFirst k (C PowerSeries.X) = (1 : PowerSeries k) ⊗ₜ[k] (PowerSeries.X : PowerSeries k) by
      simp [orderedFirst, Algebra.TensorProduct.includeRight_apply]] at hlin
  have h := congrArg (algebraMap k (branchRing k)) hab
  simp only [map_add, map_mul, map_zero] at h
  rw [← orderedLineFactorization _ _ _ _ _ h]
  exact Ideal.mul_mem_right _ _ hlin

private abbrev bivariateStage (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial (Option Unit) k ⧸ MvPolynomial.idealOfVars (Option Unit) k ^ (n + 1)

private def seriesIdeal (k : Type u) [Field k] : Ideal (PowerSeries k) :=
  Ideal.span {(PowerSeries.X : PowerSeries k)}

private def directionalReduce (k : Type u) [Field k] (n : ℕ) :
    (PowerSeries k)[X] →+* (PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1))[X] :=
  Polynomial.mapRingHom (Ideal.Quotient.mk _)

private def leftSeriesTruncation (k : Type u) [Field k] (n : ℕ) :
    PowerSeries k →+* bivariateStage k n :=
  (bivariateTruncation k n).comp PowerSeries.C

private def rightSeriesTruncation (k : Type u) [Field k] (n : ℕ) :
    PowerSeries k →+* bivariateStage k n :=
  (bivariateTruncation k n).comp (PowerSeries.mapAlgHom (Algebra.ofId k (PowerSeries k))).toRingHom

private def leftSeriesStage (k : Type u) [Field k] (n : ℕ) :
    PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1) →+* bivariateStage k n :=
  Ideal.Quotient.lift _ (leftSeriesTruncation k n) (by
    intro x hx
    rw [seriesIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, show leftSeriesTruncation k n (PowerSeries.X ^ (n + 1)) = 0 from
      by simpa only [leftSeriesTruncation, RingHom.comp_apply, map_pow] using bivariateTruncation_inner k n,
      zero_mul])

private def rightSeriesStage (k : Type u) [Field k] (n : ℕ) :
    PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1) →+* bivariateStage k n :=
  Ideal.Quotient.lift _ (rightSeriesTruncation k n) (by
    intro x hx
    rw [seriesIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, show rightSeriesTruncation k n (PowerSeries.X ^ (n + 1)) = 0 from
      by simpa only [rightSeriesTruncation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]
        using bivariateTruncation_outer k n, zero_mul])

private def bivariateFirstStage (k : Type u) [Field k] (n : ℕ) :
    (PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1))[X] →+* bivariateStage k n :=
  Polynomial.eval₂RingHom (rightSeriesStage k n)
    (leftSeriesTruncation k n PowerSeries.X)

private def bivariateSecondStage (k : Type u) [Field k] (n : ℕ) :
    (PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1))[X] →+* bivariateStage k n :=
  Polynomial.eval₂RingHom (leftSeriesStage k n)
    (rightSeriesTruncation k n PowerSeries.X)

private theorem bivariateFirstStage_factor (k : Type u) [Field k] (n : ℕ) :
    (bivariateFirstStage k n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp (orderedFirst k)) := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [bivariateFirstStage, directionalReduce, rightSeriesStage, rightSeriesTruncation,
      orderedFirst, powerSeriesTensor, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.includeRight_apply]
  · simp [bivariateFirstStage, directionalReduce, leftSeriesTruncation,
      orderedFirst, powerSeriesTensor, Algebra.TensorProduct.lift_tmul]

private theorem bivariateSecondStage_factor (k : Type u) [Field k] (n : ℕ) :
    (bivariateSecondStage k n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp (orderedSecond k)) := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [bivariateSecondStage, directionalReduce, leftSeriesStage, leftSeriesTruncation,
      orderedSecond, powerSeriesTensor, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.includeLeft_apply]
  · simp [bivariateSecondStage, directionalReduce, rightSeriesTruncation,
      orderedSecond, powerSeriesTensor, Algebra.TensorProduct.lift_tmul]

private def rationalPoint (k : Type u) [Field k] (a : k) : PrimeSpectrum k[X] :=
  PrimeSpectrum.comap (Polynomial.evalRingHom a) (⊥ : PrimeSpectrum k)

private theorem rationalPoint_mem_basicOpen (k : Type u) [Field k] (a : k) (f : k[X]) :
    rationalPoint k a ∈ PrimeSpectrum.basicOpen f ↔ f.eval a ≠ 0 := by
  change ¬ f.eval a ∈ (⊥ : Ideal k) ↔ _
  rw [Ideal.mem_bot]

private theorem rationalPoints_in_open (k : Type u) [Field k] [Infinite k]
    (U : TopologicalSpace.Opens (PrimeSpectrum k[X])) (hU : (U : Set (PrimeSpectrum k[X])).Nonempty) :
    ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ rationalPoint k a ∈ U ∧ rationalPoint k b ∈ U := by
  classical
  obtain ⟨x, hx⟩ := hU
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  have hfn : f ≠ 0 := by
    rintro rfl
    simp at hf
  let S := insert 0 f.roots.toFinset
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a S)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or, Polynomial.mem_roots hfn,
    Polynomial.IsRoot.def, S] at ha hb
  exact ⟨a, b, ha.1, hb.2.1, Ne.symm hb.1,
    hsub ((rationalPoint_mem_basicOpen k a f).2 ha.2),
    hsub ((rationalPoint_mem_basicOpen k b f).2 hb.2.2)⟩

private abbrev pairRing (k : Type u) [Field k] := MvPolynomial (Fin 2) k

/- On the affine chart the map from ordered roots to coefficients sends
(s,t) to (s+t,st). Adjoining one root of the universal monic quadratic
exhibits a free extension of rank two. -/
private def sumProduct (k : Type u) [Field k] : pairRing k →ₐ[k] pairRing k :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.X 0 * MvPolynomial.X 1)

private def rootPolynomial (k : Type u) [Field k] : (pairRing k)[X] :=
  Polynomial.X ^ 2 + Polynomial.C (-MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (MvPolynomial.X 1)

private theorem rootPolynomial_degree (k : Type u) [Field k] :
    (rootPolynomial k).IsMonicOfDegree 2 :=
  Polynomial.isMonicOfDegree_add_add_two _ _

private def rootToOrdered (k : Type u) [Field k] :
    AdjoinRoot (rootPolynomial k) →ₐ[k] pairRing k :=
  AdjoinRoot.liftAlgHom _ (sumProduct k) (MvPolynomial.X 0) (by
    simp [rootPolynomial, sumProduct]
    ring)

private def orderedToRoot (k : Type u) [Field k] :
    pairRing k →ₐ[k] AdjoinRoot (rootPolynomial k) :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then AdjoinRoot.root (rootPolynomial k)
    else AdjoinRoot.of (rootPolynomial k) (MvPolynomial.X 0) - AdjoinRoot.root (rootPolynomial k))

private theorem root_mul_other (k : Type u) [Field k] :
    AdjoinRoot.root (rootPolynomial k) *
      (AdjoinRoot.of (rootPolynomial k) (MvPolynomial.X 0) - AdjoinRoot.root (rootPolynomial k)) =
      AdjoinRoot.of (rootPolynomial k) (MvPolynomial.X 1) := by
  have h := AdjoinRoot.eval₂_root (rootPolynomial k)
  change Polynomial.eval₂ _ _
    (Polynomial.X ^ 2 + Polynomial.C (-MvPolynomial.X 0) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 1)) = _ at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_neg, Polynomial.eval₂_C, map_neg] at h
  linear_combination -h

private def orderedRootsEquiv (k : Type u) [Field k] :
    AdjoinRoot (rootPolynomial k) ≃ₐ[k] pairRing k :=
  AlgEquiv.ofAlgHom (rootToOrdered k) (orderedToRoot k)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [rootToOrdered, orderedToRoot, sumProduct])
    (by
      apply AdjoinRoot.algHom_ext'
      · apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;>
          simp [rootToOrdered, orderedToRoot, sumProduct, AdjoinRoot.ofAlgHom, root_mul_other]
      · simp [rootToOrdered, orderedToRoot])

private theorem orderedRootsEquiv_of (k : Type u) [Field k] (p : pairRing k) :
    orderedRootsEquiv k (AdjoinRoot.of (rootPolynomial k) p) = sumProduct k p :=
  show rootToOrdered k (AdjoinRoot.of (rootPolynomial k) p) = _
  by simp [rootToOrdered]

private theorem sumProduct_faithfullyFlat (k : Type u) [Field k] :
    (sumProduct k).toRingHom.FaithfullyFlat := by
  let P := AdjoinRoot.powerBasis' (rootPolynomial_degree k).monic
  letI : Module.Free (pairRing k) (AdjoinRoot (rootPolynomial k)) :=
    Module.Free.of_basis P.basis
  letI : Nontrivial (AdjoinRoot (rootPolynomial k)) :=
    (orderedRootsEquiv k).symm.injective.nontrivial
  have h₁ : (AdjoinRoot.of (rootPolynomial k)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  have h₂ : (orderedRootsEquiv k).toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.of_bijective (orderedRootsEquiv k).bijective
  have heq : (orderedRootsEquiv k).toRingHom.comp (AdjoinRoot.of (rootPolynomial k)) =
      (sumProduct k).toRingHom := RingHom.ext (orderedRootsEquiv_of k)
  rw [← heq]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ h₁ h₂

private theorem sumProduct_spec_regularEpi (k : Type u) [Field k] :
    IsRegularEpi (Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom)) := by
  let f := CommRingCat.ofHom (sumProduct k).toRingHom
  have h := (flat_and_surjective_SpecMap_iff f).2 (sumProduct_faithfullyFlat k)
  letI : Flat (Spec.map f) := h.1
  letI : Surjective (Spec.map f) := h.2
  exact isRegularEpi_of_flat_of_surjective_of_isAffine (Spec.map f)

private def graphEvaluation (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
    (σ : A →ₐ[R] A) : A ⊗[R] A →ₐ[A] A :=
  Algebra.TensorProduct.lift (Algebra.ofId A A) σ (fun _ _ => Commute.all _ _)

private theorem quadratic_kernel_pair_injective
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (b : Module.Basis (Fin 2) R A) (hb : b 0 = 1)
    (σ : A →ₐ[R] A) (hσ : b 1 ≠ σ (b 1)) :
    Function.Injective ((graphEvaluation R A (AlgHom.id R A)).toRingHom.prod
      (graphEvaluation R A σ).toRingHom) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  let t := b.baseChange A
  let a := t.repr z 0
  let c := t.repr z 1
  have h : a • ((1 : A) ⊗ₜ[R] b 0) + c • ((1 : A) ⊗ₜ[R] b 1) = z := by
    simpa only [t, Fin.sum_univ_two, Module.Basis.baseChange_apply] using t.sum_repr z
  have h₁ : a + c * b 1 = 0 := by
    have hz₁ := congrArg Prod.fst hz
    change graphEvaluation R A (AlgHom.id R A) z = 0 at hz₁
    rw [← h] at hz₁
    simpa [graphEvaluation, Algebra.smul_def, hb] using hz₁
  have h₂ : a + c * σ (b 1) = 0 := by
    have hz₂ := congrArg Prod.snd hz
    change graphEvaluation R A σ z = 0 at hz₂
    rw [← h] at hz₂
    simpa [graphEvaluation, Algebra.smul_def, hb] using hz₂
  have hc : c = 0 := by
    have hm : c * (b 1 - σ (b 1)) = 0 := by
      linear_combination h₁ - h₂
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hσ)
  have ha : a = 0 := by simpa [hc] using h₁
  rw [← h, hc, ha, zero_smul, zero_smul, add_zero]

private theorem graph_cover
    {S A : Type u} [CommRing S] [CommRing A] (f g : S →+* A)
    (h : Function.Injective (f.prod g)) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (p : PrimeSpectrum S) :
    p ∈ Set.range (PrimeSpectrum.comap f) ∪ Set.range (PrimeSpectrum.comap g) := by
  have hfg : RingHom.ker f ⊓ RingHom.ker g = ⊥ := by
    apply le_antisymm
    · intro a ha
      rcases (Ideal.mem_inf.mp ha) with ⟨hfa, hga⟩
      rw [Ideal.mem_bot]
      apply h
      ext
      · exact (RingHom.mem_ker.mp hfa).trans (map_zero f).symm
      · exact (RingHom.mem_ker.mp hga).trans (map_zero g).symm
    · exact bot_le
  have hle : RingHom.ker f ≤ p.asIdeal ∨ RingHom.ker g ≤ p.asIdeal := by
    have hp := p.isPrime
    apply hp.inf_le.mp
    rw [hfg]
    exact bot_le
  rw [range_comap_of_surjective _ _ hf, range_comap_of_surjective _ _ hg]
  exact hle

private theorem epi_of_surjective_dominant {W X : Scheme.{u}} (d : W ⟶ X)
    [IsDominant d] [IsReduced X] (hd : Function.Surjective d) : Epi d := by
  constructor
  intro Y f g hfg
  have e (x : X) : f x = g x := by
    obtain ⟨w, rfl⟩ := hd x
    exact congrArg (fun f : W ⟶ Y => f w) hfg
  let V (i : Y.affineCover.I₀) := (Y.affineCover.f i).opensRange
  let U (i : Y.affineCover.I₀) := f ⁻¹ᵁ V i
  have hU : TopologicalSpace.IsOpenCover U :=
    Y.affineCover.isOpenCover_opensRange.comap f.base.hom
  let cover := X.openCoverOfIsOpenCover U hU
  refine cover.hom_ext f g fun i => ?_
  have le' : U i ≤ g ⁻¹ᵁ V i := fun x hx => by
    change f x ∈ V i at hx
    change g x ∈ V i
    rwa [← e x]
  change (U i).ι ≫ f = (U i).ι ≫ g
  let fp : (U i).toScheme ⟶ (V i).toScheme := f.resLE (V i) (U i) le_rfl
  let gp : (U i).toScheme ⟶ (V i).toScheme := g.resLE (V i) (U i) le'
  let dp : (d ⁻¹ᵁ U i).toScheme ⟶ (U i).toScheme := d ∣_ U i
  letI : IsDominant dp := IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance _
  letI : IsAffine (Y.affineCover.X i) := by
    unfold Scheme.affineCover
    infer_instance
  letI : IsOpenImmersion (Y.affineCover.f i) := Y.affineCover.map_prop i
  letI : IsAffine (V i).toScheme := isAffineOpen_opensRange (Y.affineCover.f i)
  have heqp : dp ≫ fp = dp ≫ gp := by
    rw [← cancel_mono (V i).ι]
    simp only [Category.assoc, fp, gp, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc dp (U i).ι, dp, morphismRestrict_ι, Category.assoc, hfg]
  have heq : fp = gp := ext_of_isDominant dp heqp
  rw [← Scheme.Hom.resLE_comp_ι f (le_rfl : U i ≤ f ⁻¹ᵁ V i),
    ← Scheme.Hom.resLE_comp_ι g le']
  exact congrArg (· ≫ (V i).ι) heq

private theorem graph_product_spec_epi {S A : Type u} [CommRing S] [CommRing A]
    [_root_.IsReduced A] (f g : S →+* A)
    (h : Function.Injective (f.prod g)) (hf : Function.Surjective f)
    (hg : Function.Surjective g) :
    Epi (Spec.map (CommRingCat.ofHom (f.prod g))) := by
  letI : _root_.IsReduced S := isReduced_of_injective (f.prod g) h
  let i := Spec.map (CommRingCat.ofHom (f.prod g))
  letI : IsDominant i := by
    apply isDominant_of_of_appTop_injective
    suffices hh : Function.Injective (i.appTop ≫ (Scheme.ΓSpecIso _).hom) from
      Function.Injective.of_comp hh
    rw [Scheme.ΓSpecIso_naturality]
    exact h.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
  apply epi_of_surjective_dominant i
  intro p
  rcases graph_cover f g h hf hg p with ⟨x, hx⟩ | ⟨x, hx⟩
  · refine ⟨PrimeSpectrum.comap (RingHom.fst A A) x, ?_⟩
    change PrimeSpectrum.comap (f.prod g) (PrimeSpectrum.comap (RingHom.fst A A) x) = p
    rw [← PrimeSpectrum.comap_comp_apply]
    exact hx
  · refine ⟨PrimeSpectrum.comap (RingHom.snd A A) x, ?_⟩
    change PrimeSpectrum.comap (f.prod g) (PrimeSpectrum.comap (RingHom.snd A A) x) = p
    rw [← PrimeSpectrum.comap_comp_apply]
    exact hx

private theorem quadratic_quotient
    {R A : Type u} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (b : Module.Basis (Fin 2) R A) (hb : b 0 = 1)
    (σ : A →ₐ[R] A) (hσ : b 1 ≠ σ (b 1))
    [Module.FaithfullyFlat R A]
    {T : Scheme.{u}} (f : Spec (.of A) ⟶ T)
    (hf : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f = f) :
    ∃! g : Spec (.of R) ⟶ T, Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ g = f := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hq : Flat q ∧ Surjective q := (flat_and_surjective_SpecMap_iff _).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  letI : Flat q := hq.1
  letI : Surjective q := hq.2
  letI : IsRegularEpi q := isRegularEpi_of_flat_of_surjective_of_isAffine q
  let e := pullbackSpecIso R A A
  have hk : pullback.fst q q ≫ f = pullback.snd q q ≫ f := by
    let f₁ := graphEvaluation R A (AlgHom.id R A)
    let f₂ := graphEvaluation R A σ
    have surj (τ : A →ₐ[R] A) : Function.Surjective (graphEvaluation R A τ) := by
      intro x
      exact ⟨x ⊗ₜ[R] 1, by simp [graphEvaluation]⟩
    let d := Spec.map (CommRingCat.ofHom (f₁.toRingHom.prod f₂.toRingHom))
    letI : Epi d := graph_product_spec_epi _ _ (quadratic_kernel_pair_injective b hb σ hσ)
      (surj _) (surj _)
    let l := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A))
    let r := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom)
    have hl (τ : A →ₐ[R] A) : Spec.map (CommRingCat.ofHom (graphEvaluation R A τ).toRingHom) ≫ l =
        𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      ext x
      simp [graphEvaluation]
    have hr (τ : A →ₐ[R] A) : Spec.map (CommRingCat.ofHom (graphEvaluation R A τ).toRingHom) ≫ r =
        Spec.map (CommRingCat.ofHom τ.toRingHom) := by
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext x
      simp [graphEvaluation]
    rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc]
    rw [pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd]
    change l ≫ f = r ≫ f
    rw [← cancel_epi d, ← cancel_epi (coprodSpec A A)]
    apply coprod.hom_ext
    · have hgraph : coprod.inl ≫ coprodSpec A A ≫ d =
          Spec.map (CommRingCat.ofHom f₁.toRingHom) := by
        rw [coprodSpec_inl_assoc, ← Spec.map_comp]
        rfl
      simp only [Category.assoc, reassoc_of% hgraph]
      change Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫ l ≫ f =
        Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫ r ≫ f
      rw [← Category.assoc, ← Category.assoc, hl, hr]
      simp [f₁]
    · have hgraph : coprod.inr ≫ coprodSpec A A ≫ d =
          Spec.map (CommRingCat.ofHom f₂.toRingHom) := by
        rw [coprodSpec_inr_assoc, ← Spec.map_comp]
        rfl
      simp only [Category.assoc, reassoc_of% hgraph]
      change Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫ l ≫ f =
        Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫ r ≫ f
      rw [← Category.assoc, ← Category.assoc, hl, hr, Category.id_comp]
      exact hf.symm
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair q (IsKernelPair.of_hasPullback q) f hk
  exact ⟨g, hg, fun g' hg' => (cancel_epi q).mp (hg'.trans hg.symm)⟩

private def swapRoot (k : Type u) [Field k] :
    AdjoinRoot (rootPolynomial k) →ₐ[pairRing k] AdjoinRoot (rootPolynomial k) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId (pairRing k) (AdjoinRoot (rootPolynomial k)))
    (AdjoinRoot.of (rootPolynomial k) (MvPolynomial.X 0) - AdjoinRoot.root (rootPolynomial k))
    (by
      let z := AdjoinRoot.root (rootPolynomial k)
      let a := AdjoinRoot.of (rootPolynomial k) (MvPolynomial.X 0)
      let b := AdjoinRoot.of (rootPolynomial k) (MvPolynomial.X 1)
      have h : z * (a - z) = b := root_mul_other k
      change Polynomial.eval₂ _ (a - z) (Polynomial.X ^ 2 +
        Polynomial.C (-MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1)) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Polynomial.eval₂_C, map_neg]
      change (a - z) ^ 2 + (-a) * (a - z) + b = 0
      linear_combination -h)

private theorem sumProduct_quotient_on_roots (k : Type u) [Field k]
    {T : Scheme.{u}} (f : Spec (.of (AdjoinRoot (rootPolynomial k))) ⟶ T)
    (hf : Spec.map (CommRingCat.ofHom (swapRoot k).toRingHom) ≫ f = f) :
    ∃! g : Spec (.of (pairRing k)) ⟶ T,
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (rootPolynomial k))) ≫ g = f := by
  let P := AdjoinRoot.powerBasis' (rootPolynomial_degree k).monic
  have hd : P.dim = 2 := (rootPolynomial_degree k).natDegree_eq
  let b := P.basis.reindex (finCongr hd)
  have hb₀ : b 0 = 1 := by
    rw [Module.Basis.reindex_apply, P.basis_eq_pow]
    exact pow_zero _
  have hb₁ : b 1 = AdjoinRoot.root (rootPolynomial k) := by
    rw [Module.Basis.reindex_apply, P.basis_eq_pow]
    exact pow_one _
  letI : IsDomain (AdjoinRoot (rootPolynomial k)) :=
    Function.Injective.isDomain (orderedRootsEquiv k).toRingHom (orderedRootsEquiv k).injective
  letI : Module.Free (pairRing k) (AdjoinRoot (rootPolynomial k)) := Module.Free.of_basis b
  refine quadratic_quotient b hb₀ (swapRoot k) ?_ f hf
  rw [hb₁]
  intro h
  have h' := congrArg (orderedRootsEquiv k) h
  change rootToOrdered k (AdjoinRoot.root (rootPolynomial k)) =
    rootToOrdered k (swapRoot k (AdjoinRoot.root (rootPolynomial k))) at h'
  simpa [swapRoot, rootToOrdered, sumProduct] using h'

private def swapOrdered (k : Type u) [Field k] : pairRing k →ₐ[k] pairRing k :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)

private theorem orderedRootsEquiv_swap (k : Type u) [Field k] :
    (orderedRootsEquiv k).toRingHom.comp (swapRoot k).toRingHom =
      (swapOrdered k).toRingHom.comp (orderedRootsEquiv k).toRingHom := by
  have h : (rootToOrdered k).comp ((swapRoot k).restrictScalars k) =
      (swapOrdered k).comp (rootToOrdered k) := by
    apply AdjoinRoot.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      have hfix (r : pairRing k) : swapRoot k (AdjoinRoot.of (rootPolynomial k) r) =
          AdjoinRoot.of (rootPolynomial k) r := (swapRoot k).commutes r
      fin_cases i <;>
        simp [rootToOrdered, swapOrdered, sumProduct, AdjoinRoot.ofAlgHom, hfix, add_comm, mul_comm]
    · simp [swapRoot, rootToOrdered, swapOrdered, sumProduct]
  apply RingHom.ext
  intro x
  exact DFunLike.congr_fun h x

private theorem sumProduct_quotient (k : Type u) [Field k]
    {T : Scheme.{u}} (f : Spec (.of (pairRing k)) ⟶ T)
    (hf : Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom) ≫ f = f) :
    ∃! g : Spec (.of (pairRing k)) ⟶ T,
      Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom) ≫ g = f := by
  let e := (Scheme.Spec.mapIso (orderedRootsEquiv k).toCommRingCatIso.op).symm
  have hs : Spec.map (CommRingCat.ofHom (swapRoot k).toRingHom) ≫ e.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (swapRoot k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedRootsEquiv k).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (orderedRootsEquiv k).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change swapRoot k ((orderedRootsEquiv k).symm x) =
      (orderedRootsEquiv k).symm (swapOrdered k x)
    apply (orderedRootsEquiv k).injective
    rw [AlgEquiv.apply_symm_apply]
    have h := DFunLike.congr_fun (orderedRootsEquiv_swap k) ((orderedRootsEquiv k).symm x)
    change orderedRootsEquiv k (swapRoot k ((orderedRootsEquiv k).symm x)) =
      swapOrdered k (orderedRootsEquiv k ((orderedRootsEquiv k).symm x)) at h
    rwa [AlgEquiv.apply_symm_apply] at h
  have he : e.hom ≫ Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom) =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (rootPolynomial k))) := by
    change Spec.map (CommRingCat.ofHom (orderedRootsEquiv k).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (orderedRootsEquiv k).symm (sumProduct k x) = AdjoinRoot.of (rootPolynomial k) x
    apply (orderedRootsEquiv k).injective
    rw [AlgEquiv.apply_symm_apply, orderedRootsEquiv_of]
  obtain ⟨g, hg, hu⟩ := sumProduct_quotient_on_roots k (e.hom ≫ f) (by rw [← Category.assoc, hs, Category.assoc, hf])
  refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
  · apply (cancel_epi e.hom).mp
    rwa [← Category.assoc, he]
  · change Spec.map (CommRingCat.ofHom (AdjoinRoot.of (rootPolynomial k))) ≫ g' = e.hom ≫ f
    rw [← he, Category.assoc, hg']

end

private def factorThickening {W X Y : Scheme.{u}} (j : X ⟶ Y) (n : ℕ)
    (f : W ⟶ Y) (h : j.ker ^ (n + 1) ≤ f.ker) :
    W ⟶ (thickenings j).obj n :=
  f.toImage ≫ Scheme.IdealSheafData.inclusion h

private theorem factorThickening_comp {W X Y : Scheme.{u}} (j : X ⟶ Y) (n : ℕ)
    (f : W ⟶ Y) (h : j.ker ^ (n + 1) ≤ f.ker) :
    factorThickening j n f h ≫ (thickeningLegs j).app n = f := by
  change (f.toImage ≫ Scheme.IdealSheafData.inclusion h) ≫
    (j.ker ^ (n + 1)).subschemeι = f
  rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]

private def factorThickeningDiagram {D : ℕ ⥤ Scheme.{u}} {X Y : Scheme.{u}}
    (j : X ⟶ Y) (f : D ⟶ (Functor.const ℕ).obj Y)
    (h : ∀ n, j.ker ^ (n + 1) ≤ (f.app n).ker) :
    D ⟶ thickenings j where
  app n := factorThickening j n (f.app n) (h n)
  naturality m n a := by
    let e := (thickeningLegs j).app n
    let _ : Mono e := inferInstanceAs (Mono (j.ker ^ (n + 1)).subschemeι)
    apply (cancel_mono e).mp
    have he : (thickenings j).map a ≫ e = (thickeningLegs j).app m := by
      exact (thickeningLegs j).naturality a |>.trans (Category.comp_id _)
    simp only [Category.assoc, he, e, factorThickening_comp]
    simp

private theorem factorThickeningDiagram_comp {D : ℕ ⥤ Scheme.{u}} {X Y : Scheme.{u}}
    (j : X ⟶ Y) (f : D ⟶ (Functor.const ℕ).obj Y)
    (h : ∀ n, j.ker ^ (n + 1) ≤ (f.app n).ker) :
    factorThickeningDiagram j f h ≫ thickeningLegs j = f := by
  ext n
  apply factorThickening_comp

private theorem specialize_to_fiber {S P : Scheme.{u}} (f : P ⟶ S) [UniversallyClosed f]
    (s : S) (hs : ∀ x : S, x ⤳ s) (x : P) :
    ∃ y : P, f y = s ∧ x ⤳ y := by
  have hc := f.isClosedMap (closure ({x} : Set P)) isClosed_closure
  have hx : f x ∈ f '' closure ({x} : Set P) :=
    ⟨x, subset_closure (Set.mem_singleton x), rfl⟩
  obtain ⟨y, hy, he⟩ := (hs (f x)).mem_closed hc hx
  exact ⟨y, he, specializes_iff_mem_closure.mpr hy⟩

private theorem hom_ext_of_specializations_to_subset {X Y : Scheme.{u}}
    (S : Set X) (hS : ∀ x : X, ∃ y ∈ S, x ⤳ y) (f g : X ⟶ Y)
    (hfg : ∀ y ∈ S, f y = g y)
    (hloc : ∀ (U : X.Opens) (V : Y.Opens)
      (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V), IsAffineOpen V →
        f.resLE V U hf = g.resLE V U hg) : f = g := by
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨y, hy, hxy⟩ := hS x
  obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (U := ⊤) (x := f y) (by simp)
  have hx₁ := (hxy.map f.continuous).mem_open V.isOpen hyV
  have hx₂ := (hxy.map g.continuous).mem_open V.isOpen ((hfg y hy) ▸ hyV)
  refine ⟨(f ⁻¹ᵁ V) ⊓ (g ⁻¹ᵁ V), ⟨hx₁, hx₂⟩, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f inf_le_left,
    ← Scheme.Hom.resLE_comp_ι g inf_le_right, hloc _ _ _ _ hV]

private def tupleEval (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) : MvPolynomial (Fin (d + 1)) k →+* R :=
  (MvPolynomial.aeval x).toRingHom

private theorem tupleEval_irrelevant (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤) :
    ((polyGrading k (Fin (d + 1)))₊).toIdeal.map (tupleEval k d x) = ⊤ := by
  apply top_unique
  rw [← hx, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h := Ideal.mem_map_of_mem (tupleEval k d x)
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (coord_mem k i))
  simpa [tupleEval] using h

private def affineTuple (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤) :
    Spec (.of R) ⟶ (projectiveSpace k d).left :=
  Proj.fromOfGlobalSections _ (((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x))
    (by
      rw [← Ideal.map_map, tupleEval_irrelevant k d x hx, Ideal.map_top])

private theorem affineTuple_over (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤) :
    affineTuple k d x hx ≫ (projectiveSpace k d).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  let f := ((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x)
  change Proj.fromOfGlobalSections _ f _ ≫ Proj.toSpecZero _ ≫
    Spec.map (CommRingCat.ofHom (projConstants k _)) = _
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc]
  rw [← Spec.map_comp]
  have h : (CommRingCat.ofHom (projConstants k (Fin (d + 1))) ≫
      CommRingCat.ofHom (f.comp (algebraMap _ _))) =
      CommRingCat.ofHom (((Scheme.ΓSpecIso (.of R)).inv).hom.comp (algebraMap k R)) := by
    apply CommRingCat.hom_ext
    ext a
    change f (↑(projConstants k (Fin (d + 1)) a)) = _
    rw [projConstants_apply]
    change (Scheme.ΓSpecIso (.of R)).inv (tupleEval k d x (MvPolynomial.C a)) =
      (Scheme.ΓSpecIso (.of R)).inv (algebraMap k R a)
    rw [show tupleEval k d x (MvPolynomial.C a) = algebraMap k R a from MvPolynomial.aeval_C _ _]
  rw [h, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc]
  rw [show CommRingCat.ofHom ((Scheme.ΓSpecIso (.of R)).inv).hom = (Scheme.ΓSpecIso (.of R)).inv from rfl]
  rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]

private theorem affineTuple_preimage (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤) (i : Fin (d + 1)) :
    affineTuple k d x hx ⁻¹ᵁ Proj.basicOpen (polyGrading k _) (MvPolynomial.X i) =
      (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv (x i)) := by
  let f := ((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x)
  change Proj.fromOfGlobalSections (polyGrading k (Fin (d + 1))) f _ ⁻¹ᵁ _ = _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.zero_lt_one (coord_mem k i)]
  simp [f, tupleEval] <;> rfl

private theorem affineTuple_span_of_unit {R : Type u} [CommRing R] {d : ℕ}
    {x : Fin (d + 1) → R} {i : Fin (d + 1)} (hu : IsUnit (x i)) :
    Ideal.span (Set.range x) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hu

open scoped TensorProduct

private def coordAlgebra (k : Type u) [Field k] {ι : Type v} (i : ι) :
    Algebra k (coordAway k i) :=
  ((algebraMap (polyGrading k ι 0) (coordAway k i)).comp (projConstants k ι)).toAlgebra

private lemma coordCover_base (k : Type u) [Field k] (d : ℕ) (i : Fin (d + 1)) :
    letI := coordAlgebra k i
    (coordCover k d).f i ≫ (projectiveSpace k d).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (coordAway k i))) := by
  change (Proj.awayι _ _ _ _) ≫ Proj.toSpecZero _ ≫
    Spec.map (CommRingCat.ofHom (projConstants k _)) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private def linePair (k : Type u) [Field k] :=
  pullback (projectiveSpace k 1).hom (projectiveSpace k 1).hom

private def linePairOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (pullback.fst (projectiveSpace k 1).hom (projectiveSpace k 1).hom ≫
    (projectiveSpace k 1).hom)

private def powerTwoIsoLinePair (k : Type u) [Field k] :
    cartesianPower (projectiveSpace k 1) 2 ≅ linePairOver k := by
  let C := projectiveSpace k 1
  let P := cartesianPower C 2
  let π (i : Fin 2) := Pi.π (fun _ : Fin 2 => C) i
  let f : P ⟶ linePairOver k :=
    Over.homMk (pullback.lift (π 0).left (π 1).left
        ((Over.w (π 0)).trans (Over.w (π 1)).symm)) (by
          change pullback.lift _ _ _ ≫ pullback.fst C.hom C.hom ≫ C.hom = P.hom
          rw [pullback.lift_fst_assoc]
          exact Over.w (π 0))
  let f₀ : linePairOver k ⟶ C :=
    Over.homMk (pullback.fst C.hom C.hom) rfl
  let f₁ : linePairOver k ⟶ C :=
    Over.homMk (pullback.snd C.hom C.hom) pullback.condition.symm
  let g : linePairOver k ⟶ P := Pi.lift (fun i => if i = 0 then f₀ else f₁)
  refine ⟨f, g, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    fin_cases i
    · apply Over.OverMorphism.ext
      change pullback.lift (π 0).left (π 1).left _ ≫ pullback.fst C.hom C.hom = (π 0).left
      exact pullback.lift_fst _ _ _
    · apply Over.OverMorphism.ext
      change pullback.lift (π 0).left (π 1).left _ ≫ pullback.snd C.hom C.hom = (π 1).left
      exact pullback.lift_snd _ _ _
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have h : g.left ≫ (π 0).left = pullback.fst C.hom C.hom :=
        congrArg Over.Hom.left (by simp [g, π] : g ≫ π 0 = f₀)
      change g.left ≫ pullback.lift (π 0).left (π 1).left _ ≫ pullback.fst C.hom C.hom =
        𝟙 _ ≫ pullback.fst C.hom C.hom
      exact (congrArg (g.left ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h.trans (Category.id_comp _).symm)
    · have h : g.left ≫ (π 1).left = pullback.snd C.hom C.hom :=
        congrArg Over.Hom.left (by simp [g, π] : g ≫ π 1 = f₁)
      change g.left ≫ pullback.lift (π 0).left (π 1).left _ ≫ pullback.snd C.hom C.hom =
        𝟙 _ ≫ pullback.snd C.hom C.hom
      exact (congrArg (g.left ≫ ·) (pullback.lift_snd _ _ _)).trans
        (h.trans (Category.id_comp _).symm)

private def linePairCover (k : Type u) [Field k] : (linePair k).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight (coordCover k 1).openCover (coordCover k 1).openCover
    (projectiveSpace k 1).hom (projectiveSpace k 1).hom

private def normalizedCoord (k : Type u) [Field k] (i r : Fin 2) : coordAway k i :=
  coordRatio k i r

private def pairCoefficients {R : Type u} [CommRing R] (x y : Fin 2 → R) : Fin 3 → R :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1]

private theorem pairCoefficients_span {R : Type u} [CommRing R] (x y : Fin 2 → R)
    (i j : Fin 2) (hi : x i = 1) (hj : y j = 1) :
    Ideal.span (Set.range (pairCoefficients x y)) = ⊤ := by
  let I := Ideal.span (Set.range (pairCoefficients x y))
  have hm (r : Fin 3) : pairCoefficients x y r ∈ I := Ideal.subset_span ⟨r, rfl⟩
  apply (Ideal.eq_top_iff_one I).mpr
  fin_cases i <;> fin_cases j
  · change x 0 = 1 at hi
    change y 0 = 1 at hj
    simpa [pairCoefficients, hi, hj] using hm 0
  · change x 0 = 1 at hi
    change y 1 = 1 at hj
    have h₀ : y 0 ∈ I := by simpa [pairCoefficients, hi] using hm 0
    have h₁ : 1 + x 1 * y 0 ∈ I := by simpa [pairCoefficients, hi, hj] using hm 1
    simpa using I.sub_mem h₁ (I.mul_mem_left (x 1) h₀)
  · change x 1 = 1 at hi
    change y 0 = 1 at hj
    have h₀ : x 0 ∈ I := by simpa [pairCoefficients, hj] using hm 0
    have h₁ : x 0 * y 1 + 1 ∈ I := by simpa [pairCoefficients, hi, hj] using hm 1
    rw [mul_comm (x 0) (y 1), add_comm] at h₁
    simpa using I.sub_mem h₁ (I.mul_mem_left (y 1) h₀)
  · change x 1 = 1 at hi
    change y 1 = 1 at hj
    simpa [pairCoefficients, hi, hj] using hm 2

section

open scoped Polynomial
open Polynomial

private def linearRoot (k : Type u) [Field k] (a : k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0

/- In affine coordinates u = s+t and v = st, the line s = a + c t
maps into (1+c)²v = c(u-a)(u-b) for a + cb = 0. The special line v = 0
therefore meets this conic at the two selected values of u. -/
private def branchConic (k : Type u) [Field k] (a b c : k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.C ((1 + c)^2) * (MvPolynomial.X 2 * MvPolynomial.X 0) -
    MvPolynomial.C c * (MvPolynomial.rename Fin.castSucc (linearRoot k a) *
      MvPolynomial.rename Fin.castSucc (linearRoot k b))

private theorem dropLastCoord_conic (k : Type u) [Field k] (a b c : k) :
    dropLastCoord k (branchConic k a b c) =
      -(MvPolynomial.C c * (linearRoot k a * linearRoot k b)) := by
  simp only [branchConic, map_sub, map_mul, dropLastCoord_rename]
  have h₂ : dropLastCoord k (MvPolynomial.X 2) = 0 := by
    change MvPolynomial.aeval (lastCoordValue k) (MvPolynomial.X 2) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hC : dropLastCoord k (MvPolynomial.C c) = MvPolynomial.C c := by
    change MvPolynomial.aeval (lastCoordValue k) (MvPolynomial.C c) = _
    simp
  rw [h₂, hC, zero_mul, mul_zero, zero_sub]

private theorem branchConic_preimage (k : Type u) [Field k] (a b c : k) (hc : c ≠ 0) :
    projectiveLineInPlane k ⁻¹ᵁ Proj.basicOpen (polyGrading k (Fin 3)) (branchConic k a b c) =
      Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a) ⊓
        Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k b) := by
  change Proj.map (dropLastCoord k) (dropLastCoord_irrelevant k) ⁻¹ᵁ _ = _
  rw [Proj.map_preimage_basicOpen, dropLastCoord_conic, ← neg_mul, Proj.basicOpen_mul,
    Proj.basicOpen_mul]
  have hu : IsUnit (-(MvPolynomial.C c : MvPolynomial (Fin 2) k)) :=
    (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc)).neg
  have htop :
      Proj.basicOpen (polyGrading k (Fin 2)) (- MvPolynomial.C c) = ⊤ := by
    apply top_unique
    intro x _
    change _ ∉ x.asHomogeneousIdeal.toIdeal
    exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  rw [htop, top_inf_eq]

private theorem finiteChart_contains_roots (k : Type u) [Field k] (a : k)
    (x : (projectiveSpace k 1).left)
    (hx : x ∉ Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a)) :
    x ∈ Proj.basicOpen (polyGrading k (Fin 2)) (MvPolynomial.X 0) := by
  change ¬ (_ ∉ _) at hx
  change _ ∉ _
  intro h₀
  have hroot : linearRoot k a ∈ x.asHomogeneousIdeal.toIdeal := not_not.mp hx
  have h₁ : MvPolynomial.X 1 ∈ x.asHomogeneousIdeal.toIdeal := by
    have h := x.asHomogeneousIdeal.toIdeal.add_mem hroot
      (x.asHomogeneousIdeal.toIdeal.mul_mem_left (MvPolynomial.C a) h₀)
    simpa [linearRoot] using h
  have hcover : x ∈ ⨆ i : Fin 2, Proj.basicOpen (polyGrading k (Fin 2)) (MvPolynomial.X i) := by
    rw [coord_cover_eq_top k 1]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hcover
  fin_cases i
  · exact hi h₀
  · exact hi h₁

private theorem linearRoot_homogeneous (k : Type u) [Field k] (a : k) :
    linearRoot k a ∈ polyGrading k (Fin 2) 1 := by
  apply (polyGrading k (Fin 2) 1).sub_mem (coord_mem k 1)
  have hm := SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_C (Fin 2) a)
    (coord_mem k (0 : Fin 2))
  simpa using hm

private def lineChartZero (k : Type u) [Field k] :
    Spec (.of (coordAway k (0 : Fin 2))) ⟶ Proj (polyGrading k (Fin 2)) :=
  Proj.awayι _ (MvPolynomial.X (0 : Fin 2)) (coord_mem k _) Nat.zero_lt_one

private instance lineChartZero_open (k : Type u) [Field k] : IsOpenImmersion (lineChartZero k) := by
  unfold lineChartZero
  infer_instance

private theorem affine_chart_linearRoot (k : Type u) [Field k] (a : k) :
    (lineChartZero k) ⁻¹ᵁ Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a) =
      PrimeSpectrum.basicOpen
        (Away.mk _ (coord_mem k (0 : Fin 2)) 1 (linearRoot k a)
          (by simpa using linearRoot_homogeneous k a)) := by
  change Proj.awayι _ (MvPolynomial.X (0 : Fin 2)) (coord_mem k _) Nat.zero_lt_one ⁻¹ᵁ _ = _
  rw [Proj.awayι_preimage_basicOpen _ _ Nat.zero_lt_one (linearRoot_homogeneous k a) Nat.zero_lt_one]
  apply congrArg PrimeSpectrum.basicOpen
  apply (ext_iff_val _ _).2
  simp [Away.isLocalizationElem, Away.mk]

private def finiteChartPolynomial (k : Type u) [Field k] :
    coordAway k (0 : Fin 2) ≃+* Polynomial k := by
  letI : Unique { j : Fin 2 // j ≠ 0 } :=
    ⟨⟨⟨1, by decide⟩⟩, fun ⟨j, hj⟩ => by apply Subtype.ext; fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
  exact (coordEquiv k (0 : Fin 2)).symm.trans
    (MvPolynomial.uniqueAlgEquiv k {j : Fin 2 // j ≠ 0}).toRingEquiv

private theorem linearRoot_affinePolynomial (k : Type u) [Field k] (a : k) :
    finiteChartPolynomial k
      (Away.mk _ (coord_mem k (0 : Fin 2)) 1 (linearRoot k a)
        (by simpa using linearRoot_homogeneous k a)) = Polynomial.X - Polynomial.C a := by
  have h (x : coordAway k (0 : Fin 2)) : (coordEquiv k (0 : Fin 2)).symm x = coordToPoly k 0 x := by
    obtain ⟨y, rfl⟩ := coordFromPoly_surj k (0 : Fin 2) x
    exact ((coordEquiv k (0 : Fin 2)).symm_apply_apply y).trans
      (DFunLike.congr_fun (coordToPoly_fromPoly k (0 : Fin 2)) y).symm
  unfold finiteChartPolynomial
  rw [RingEquiv.trans_apply, h, coordToPoly_mk]
  simp [coordEval, linearRoot]

private def finiteChart (k : Type u) [Field k] :
    Spec (.of (Polynomial k)) ⟶ (projectiveSpace k 1).left :=
  Spec.map (CommRingCat.ofHom (finiteChartPolynomial k).toRingHom) ≫ (lineChartZero k)

private instance finiteChart_open (k : Type u) [Field k] : IsOpenImmersion (finiteChart k) := by
  let e := (finiteChartPolynomial k).toCommRingCatIso
  have h : IsIso (Spec.map (CommRingCat.ofHom (finiteChartPolynomial k).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso e.op).hom)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (finiteChartPolynomial k).toRingHom) ≫
    lineChartZero k)
  exact IsOpenImmersion.comp _ _

private theorem finiteChart_range (k : Type u) [Field k] :
    Set.range (finiteChart k) =
      (Proj.basicOpen (polyGrading k (Fin 2)) (MvPolynomial.X 0) :
        Set ↥(Proj (polyGrading k (Fin 2)))) := by
  let e := (finiteChartPolynomial k).toCommRingCatIso
  have h : Function.Surjective (Spec.map (CommRingCat.ofHom (finiteChartPolynomial k).toRingHom)) :=
    (fun z => ⟨(Scheme.Spec.mapIso e.op).inv z,
      congrArg (fun m : Spec (.of (coordAway k (0 : Fin 2))) ⟶ _ => m z)
        (Scheme.Spec.mapIso e.op).inv_hom_id⟩)
  change Set.range ((lineChartZero k) ∘ (Spec.map (CommRingCat.ofHom (finiteChartPolynomial k).toRingHom))) = _
  rw [Function.Surjective.range_comp h]
  exact congrArg SetLike.coe (Proj.opensRange_awayι _ _ _ _)

private def projectiveLinePoint (k : Type u) [Field k] (a : k) : (projectiveSpace k 1).left :=
  finiteChart k (rationalPoint k a)

set_option maxHeartbeats 800000 in
private theorem finiteChart_preimage_root (k : Type u) [Field k] (a : k) :
    finiteChart k ⁻¹ᵁ Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a) =
      PrimeSpectrum.basicOpen (X - C a) := by
  change (Spec.map (CommRingCat.ofHom (finiteChartPolynomial k).toRingHom) ≫
    (lineChartZero k)) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, affine_chart_linearRoot]
  change TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap
    (finiteChartPolynomial k).toRingHom, PrimeSpectrum.continuous_comap _⟩
    (PrimeSpectrum.basicOpen _) = _
  rw [PrimeSpectrum.comap_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (linearRoot_affinePolynomial k a)

private theorem finiteChart_unique_root (k : Type u) [Field k] (a : k)
    (x : PrimeSpectrum (Polynomial k)) :
    x ∉ PrimeSpectrum.basicOpen (X - C a) ↔ x = rationalPoint k a := by
  have hp : (rationalPoint k a).asIdeal = Ideal.span {X - C a} := by
    change RingHom.ker (Polynomial.evalRingHom a) = _
    exact Polynomial.ker_evalRingHom a
  have hm : (rationalPoint k a).asIdeal.IsMaximal := by
    change (RingHom.ker (Polynomial.evalRingHom a)).IsMaximal
    exact RingHom.ker_isMaximal_of_surjective _ fun b => ⟨C b, eval_C⟩
  constructor
  · intro hx
    have hx' : X - C a ∈ x.asIdeal := not_not.mp hx
    apply PrimeSpectrum.ext
    exact (hm.eq_of_le x.isPrime.ne_top (by rwa [hp, Ideal.span_singleton_le_iff_mem])).symm
  · rintro rfl
    rw [rationalPoint_mem_basicOpen]
    simp

private theorem projectiveLine_root_complement (k : Type u) [Field k] (a : k)
    (x : (projectiveSpace k 1).left) :
    x ∉ Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a) ↔ x = projectiveLinePoint k a := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := (show x ∈ Set.range (finiteChart k) by
      rw [finiteChart_range]
      exact finiteChart_contains_roots k a x hx)
    change y ∉ (finiteChart k ⁻¹ᵁ Proj.basicOpen _ (linearRoot k a)) at hx
    rw [finiteChart_preimage_root] at hx
    have h : (y : PrimeSpectrum (Polynomial k)) = rationalPoint k a :=
      (finiteChart_unique_root k a y).1 hx
    exact congrArg (finiteChart k) h
  · rintro rfl
    change rationalPoint k a ∉ (finiteChart k ⁻¹ᵁ Proj.basicOpen _ (linearRoot k a))
    rw [finiteChart_preimage_root]
    exact (finiteChart_unique_root k a _).2 rfl

private theorem projectiveLinePoint_closed (k : Type u) [Field k] (a : k) :
    IsClosed ({projectiveLinePoint k a} : Set (projectiveSpace k 1).left) := by
  have e : ({projectiveLinePoint k a} : Set (projectiveSpace k 1).left) =
      (Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a)).carrierᶜ := by
    ext x
    exact (projectiveLine_root_complement k a x).symm
  rw [e]
  exact (Proj.basicOpen _ _).isOpen.isClosed_compl

private theorem projectiveLinePoint_injective (k : Type u) [Field k] :
    Function.Injective (projectiveLinePoint k) := by
  intro a b h
  have h' : rationalPoint k a = rationalPoint k b :=
    (finiteChart k).isOpenEmbedding.injective h
  by_contra hne
  have ha : rationalPoint k a ∉ PrimeSpectrum.basicOpen (X - C a) :=
    (finiteChart_unique_root k a _).2 rfl
  rw [h', rationalPoint_mem_basicOpen] at ha
  exact ha (by simp [sub_ne_zero.mpr (Ne.symm hne)])

private theorem projectiveLinePoint_in_open (k : Type u) [Field k] [Infinite k]
    (U : (projectiveSpace k 1).left.Opens) (hU : (U : Set ((projectiveSpace k 1).left)).Nonempty) :
    ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      projectiveLinePoint k a ∈ U ∧ projectiveLinePoint k b ∈ U := by
  let g := projectiveGeneric k 1
  obtain ⟨x, hx⟩ := hU
  have hgx : g ⤳ x := specializes_iff_mem_closure.mpr
    ((ProjectiveSpectrum.le_iff_mem_closure _ g x).mp
      (show g.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le))
  have hgU : g ∈ U := hgx.mem_open U.isOpen hx
  have hgChart : g ∈ Proj.basicOpen (polyGrading k (Fin 2)) (MvPolynomial.X 0) := by
    change MvPolynomial.X (0 : Fin 2) ∉
      (⊥ : HomogeneousIdeal (polyGrading k (Fin 2))).toIdeal
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
    exact MvPolynomial.X_ne_zero _
  obtain ⟨y, hy⟩ := (show g ∈ Set.range (finiteChart k) by
    rw [finiteChart_range]
    exact hgChart)
  refine rationalPoints_in_open k (finiteChart k ⁻¹ᵁ U) ⟨y, ?_⟩
  change finiteChart k y ∈ U
  rw [hy]
  exact hgU

private theorem conic_meets_line (k : Type u) [Field k] (a b c : k) (hc : c ≠ 0) :
    Set.range (projectiveLineInPlane k) \
        (Proj.basicOpen (polyGrading k (Fin 3)) (branchConic k a b c) :
          Set ↥(Proj (polyGrading k (Fin 3)))) ⊆
      {projectiveLineInPlane k (projectiveLinePoint k a),
        projectiveLineInPlane k (projectiveLinePoint k b)} := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  change x ∉ (projectiveLineInPlane k ⁻¹ᵁ Proj.basicOpen _ (branchConic k a b c)) at hx
  rw [branchConic_preimage k a b c hc] at hx
  by_cases ha : x ∈ Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k a)
  · have hb : x ∉ Proj.basicOpen (polyGrading k (Fin 2)) (linearRoot k b) :=
      fun hb => hx ⟨ha, hb⟩
    rw [(projectiveLine_root_complement k b x).1 hb]
    exact Set.mem_insert_of_mem _ rfl
  · rw [(projectiveLine_root_complement k a x).1 ha]
    exact Set.mem_insert _ _

private theorem projectiveLinePoint_image_closed (k : Type u) [Field k] (a : k) :
    IsClosed ({projectiveLineInPlane k (projectiveLinePoint k a)} :
      Set (projectiveSpace k 2).left) := by
  letI := projectiveLineInPlane_closed k
  rw [← Set.image_singleton]
  exact (projectiveLineInPlane k).isClosedEmbedding.isClosedMap _ (projectiveLinePoint_closed k a)

end

section

open scoped Polynomial
open Polynomial

private def directionalStageChange (k : Type u) [Field k] {m n : ℕ} (h : m ≤ n) :
    (PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1))[X] →+*
      (PowerSeries k ⧸ (seriesIdeal k) ^ (m + 1))[X] :=
  Polynomial.mapRingHom (Ideal.Quotient.factorPow (seriesIdeal k) (Nat.succ_le_succ h))

private theorem directionalStageChange_reduce (k : Type u) [Field k] {m n : ℕ}
    (h : m ≤ n) :
    (directionalStageChange k h).comp (directionalReduce k n) = directionalReduce k m := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [directionalStageChange, directionalReduce]
  · simp [directionalStageChange, directionalReduce]

private theorem bivariateStageChange_truncation (k : Type u) [Field k] {m n : ℕ}
    (h : m ≤ n) :
    (Ideal.Quotient.factorPow (MvPolynomial.idealOfVars (Option Unit) k)
        (Nat.succ_le_succ h)).comp (bivariateTruncation k n) = bivariateTruncation k m := by
  apply RingHom.ext
  intro x
  let I := MvPolynomial.idealOfVars (Option Unit) k
  have e := (adicCocone I).w (homOfLE (Nat.succ_le_succ h))
  exact congrArg (fun f => f.unop.hom (iteratedSeriesEquivCompletion k x)) e

private theorem bivariateStage_natural (k : Type u) [Field k]
    (s : (PowerSeries k)[X] →+* branchRing k)
    (stage : ∀ n, (PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1))[X] →+* bivariateStage k n)
    (hs : ∀ n, (stage n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp s))
    {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (MvPolynomial.idealOfVars (Option Unit) k)
        (Nat.succ_le_succ h)).comp (stage n) =
      (stage m).comp (directionalStageChange k h) := by
  apply RingHom.ext
  intro x
  have hsurj : Function.Surjective (directionalReduce k n) :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨y, rfl⟩ := hsurj x
  have heq :
      ((Ideal.Quotient.factorPow (MvPolynomial.idealOfVars (Option Unit) k)
        (Nat.succ_le_succ h)).comp (stage n)).comp (directionalReduce k n) =
          ((stage m).comp (directionalStageChange k h)).comp (directionalReduce k n) := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hs n, directionalStageChange_reduce k h, hs m,
      ← RingHom.comp_assoc, bivariateStageChange_truncation k h]
  exact DFunLike.congr_fun heq y

end

section

open scoped Polynomial

private theorem branchConic_homogeneous (k : Type u) [Field k] (a b c : k) :
    branchConic k a b c ∈ polyGrading k (Fin 3) 2 := by
  let 𝒜 := polyGrading k (Fin 3)
  have root (x : k) : MvPolynomial.rename Fin.castSucc (linearRoot k x) ∈ 𝒜 1 := by
    have h₁ : MvPolynomial.X ((1 : Fin 2).castSucc) ∈ 𝒜 1 := coord_mem k _
    have h₂ : MvPolynomial.C x * MvPolynomial.X ((0 : Fin 2).castSucc) ∈ 𝒜 1 :=
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_C (Fin 3) x)
        (coord_mem k ((0 : Fin 2).castSucc))
    simpa only [linearRoot, map_sub, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
      using (𝒜 1).sub_mem h₁ h₂
  have h₁ : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) k) * MvPolynomial.X 0 ∈ 𝒜 2 :=
    SetLike.mul_mem_graded (coord_mem k (2 : Fin 3)) (coord_mem k (0 : Fin 3))
  have h₂ : MvPolynomial.rename Fin.castSucc (linearRoot k a) *
      MvPolynomial.rename Fin.castSucc (linearRoot k b) ∈ 𝒜 2 :=
    SetLike.mul_mem_graded (root a) (root b)
  exact (𝒜 2).sub_mem
    (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_C (Fin 3) ((1 + c)^2)) h₁)
    (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_C (Fin 3) c) h₂)

private theorem affineTuple_preimage_homogeneous (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R] (d : ℕ)
    (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    {n : ℕ} {r : MvPolynomial (Fin (d + 1)) k} (hn : 0 < n)
    (hr : r ∈ polyGrading k (Fin (d + 1)) n) :
    affineTuple k d x hx ⁻¹ᵁ Proj.basicOpen (polyGrading k (Fin (d + 1))) r =
      PrimeSpectrum.basicOpen (tupleEval k d x r) := by
  let f := ((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x)
  change Proj.fromOfGlobalSections (polyGrading k (Fin (d + 1))) f _ ⁻¹ᵁ _ = _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ hn hr]
  exact basicOpen_eq_of_affine _

private def branchTuple (k : Type u) [Field k] : Fin 3 → branchRing k :=
  let s := (PowerSeries.X : PowerSeries k) ⊗ₜ[k] (1 : PowerSeries k)
  let t := (1 : PowerSeries k) ⊗ₜ[k] (PowerSeries.X : PowerSeries k)
  ![1, s + t, s * t]

private def branchTupleMap (k : Type u) [Field k] :
    Spec (.of (branchRing k)) ⟶ (projectiveSpace k 2).left :=
  affineTuple k 2 (branchTuple k) (affineTuple_span_of_unit (i := 0) isUnit_one)

private theorem finite_branch_prime (k : Type u) [Field k] (a b c : k)
    (hc : c ≠ 0) (hab : a + c * b = 0) :
    ∃ z : Spec (.of (branchRing k)),
      (Spec.map (CommRingCat.ofHom (orderedFirst k))) z ⤳
        (PrimeSpectrum.comap (closedEvaluation k a) (⊥ : PrimeSpectrum k) :
          PrimeSpectrum (PowerSeries k)[X]) ∧
      (Spec.map (CommRingCat.ofHom (orderedSecond k))) z ⤳
        (PrimeSpectrum.comap (closedEvaluation k b) (⊥ : PrimeSpectrum k) :
          PrimeSpectrum (PowerSeries k)[X]) ∧
      branchTupleMap k z ∉ Proj.basicOpen (polyGrading k (Fin 3)) (branchConic k a b c) := by
  obtain ⟨z, hl, hr⟩ := orderedBranchPrime k a b c hc hab
  refine ⟨z, branchSpecializes k a c _ hl, branchSpecializes k b c⁻¹ _ hr, ?_⟩
  change z ∉ (branchTupleMap k ⁻¹ᵁ Proj.basicOpen _ (branchConic k a b c))
  unfold branchTupleMap
  rw [affineTuple_preimage_homogeneous k 2 _ _ (by decide) (branchConic_homogeneous k a b c)]
  change ¬ _ ∉ z.asIdeal
  apply not_not_intro
  convert orderedFirst_in_conic k a b c hab z hl using 1
  simp [tupleEval, branchConic, linearRoot, branchTuple, Matrix.cons_val_one, mul_assoc]

end

section

private theorem projectiveSpace_proper (k : Type u) [Field k] (d : ℕ) :
    IsProper (projectiveSpace k d).hom := by
  let ι := Fin (d + 1)
  let A := MvPolynomial ι k
  let 𝒜 := polyGrading k ι
  let f : k →+* 𝒜 0 := projConstants k ι
  have hf : Function.Injective f := by
    intro a b e
    apply MvPolynomial.C_injective (σ := ι)
    exact (projConstants_apply k ι a).symm.trans
      ((congrArg Subtype.val e).trans (projConstants_apply k ι b))
  let _ : IsIso (Spec.map (CommRingCat.ofHom f)) :=
    inferInstanceAs (IsIso (Spec.map
      (RingEquiv.ofBijective f ⟨hf, projConstants_surj k ι⟩).toCommRingCatIso.hom))
  have hcomp : ((algebraMap (𝒜 0) A).comp f).FiniteType := by
    have e : (algebraMap (𝒜 0) A).comp f = algebraMap k A :=
      RingHom.ext fun a => projConstants_apply k ι a
    rw [e]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let _ : Algebra.FiniteType (𝒜 0) A :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType hcomp)
  change IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom f))
  infer_instance

private abbrev seriesQuotient (k : Type u) [Field k] (n : ℕ) :=
  PowerSeries k ⧸ (seriesIdeal k) ^ (n + 1)

private abbrev relativeLine (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :=
  pullback (projectiveSpace k 1).hom (Spec.map (CommRingCat.ofHom (algebraMap k A)))

private def relativeLineMap (k : Type u) [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) : relativeLine k B ⟶ relativeLine k A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)
    rw [Category.assoc, h, pullback.condition])

private theorem relativeLineMap_comp (k : Type u) [Field k]
    {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] [Algebra k A] [Algebra k B]
    [Algebra k D] (f : A →ₐ[k] B) (g : B →ₐ[k] D) :
    relativeLineMap k g ≫ relativeLineMap k f = relativeLineMap k (g.comp f) := by
  apply pullback.hom_ext
  · simp only [relativeLineMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, relativeLineMap, pullback.lift_snd]
    simp only [pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp]
    rfl

open scoped Polynomial TensorProduct

private def seriesChange (k : Type u) [Field k] {m n : ℕ} (h : m ≤ n) :
    seriesQuotient k n →ₐ[k] seriesQuotient k m :=
  { toRingHom := Ideal.Quotient.factorPow (seriesIdeal k) (Nat.succ_le_succ h)
    commutes' := fun _ => rfl }

private def seriesReduce (k : Type u) [Field k] (n : ℕ) :
    PowerSeries k →ₐ[k] seriesQuotient k n :=
  Ideal.Quotient.mkₐ k _

private theorem seriesChange_reduce (k : Type u) [Field k] {m n : ℕ} (h : m ≤ n) :
    (seriesChange k h).comp (seriesReduce k n) = seriesReduce k m := by
  ext x
  rfl

/- The directional stages are projective lines over the truncated series
rings. Fixing the second root to be the nilpotent parameter maps the nth
stage into the nth thickening of the special line. -/
private def directionalDiagram (k : Type u) [Field k] : ℕ ⥤ Scheme.{u} where
  obj n := relativeLine k (seriesQuotient k n)
  map f := relativeLineMap k (seriesChange k f.le)
  map_id n := by
    apply pullback.hom_ext
    · simp only [relativeLineMap, pullback.lift_fst, Category.id_comp]
    · simp only [relativeLineMap, pullback.lift_snd, Category.id_comp]
      rw [show (seriesChange k (le_refl n)).toRingHom = RingHom.id _ from by
        apply RingHom.ext
        intro x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl]
      simp
  map_comp f g := by
    rw [relativeLineMap_comp]
    congr 1
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

private def directionalCocone (k : Type u) [Field k] : Cocone (directionalDiagram k) :=
  Cocone.mk (relativeLine k (PowerSeries k)) {
    app n := relativeLineMap k (seriesReduce k n)
    naturality m n f := by
      change relativeLineMap k (seriesChange k f.le) ≫ relativeLineMap k (seriesReduce k n) =
        relativeLineMap k (seriesReduce k m) ≫ 𝟙 _
      rw [Category.comp_id, relativeLineMap_comp, seriesChange_reduce] }

private def relativeLinePoint (k : Type u) [Field k]
    {A R : Type u} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (x : R) (b : A →ₐ[k] R) : Spec (.of R) ⟶ relativeLine k A :=
  pullback.lift
    (affineTuple k 1 ![1, x] (affineTuple_span_of_unit (i := 0) isUnit_one))
    (Spec.map (CommRingCat.ofHom b.toRingHom))
    (by
      rw [affineTuple_over, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext b.comp_algebraMap.symm))

private theorem relativeLinePoint_changeBase (k : Type u) [Field k]
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra k A] [Algebra k B] [Algebra k R]
    (x : R) (b : B →ₐ[k] R) (f : A →ₐ[k] B) :
    relativeLinePoint k x b ≫ relativeLineMap k f = relativeLinePoint k x (b.comp f) := by
  apply pullback.hom_ext
  · simp only [relativeLineMap, relativeLinePoint, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · simp only [relativeLineMap, relativeLinePoint, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, ← Spec.map_comp]
    rfl

private theorem seriesReduce_X_nilpotent (k : Type u) [Field k] (n : ℕ) :
    seriesReduce k n PowerSeries.X ^ (n + 1) = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _)

private theorem relativeLine_fiber_specializes (k : Type u) [Field k]
    (x : relativeLine k (PowerSeries k)) :
    ∃ y : relativeLine k (PowerSeries k),
      (pullback.snd _ _ : relativeLine k (PowerSeries k) ⟶ Spec (.of (PowerSeries k))) y =
        IsLocalRing.closedPoint (PowerSeries k) ∧ x ⤳ y := by
  let _ : IsProper (projectiveSpace k 1).hom := projectiveSpace_proper k 1
  let _ : IsProper (pullback.snd _ _ : relativeLine k (PowerSeries k) ⟶ _) := inferInstance
  exact specialize_to_fiber (pullback.snd _ _) _ IsLocalRing.specializes_closedPoint x

end

section

open scoped Polynomial

private def polynomialToSeries (k : Type u) [CommRing k] :
    (PowerSeries k)[X] →+* PowerSeries k[X] :=
  Polynomial.eval₂RingHom (PowerSeries.map (Polynomial.C : k →+* k[X]))
    (PowerSeries.C Polynomial.X)

private theorem coeff_polynomialToSeries (k : Type u) [CommRing k]
    (p : (PowerSeries k)[X]) (n i : ℕ) :
    (PowerSeries.coeff n (polynomialToSeries k p)).coeff i =
      PowerSeries.coeff n (p.coeff i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial j a =>
    rw [show polynomialToSeries k (Polynomial.monomial j a) =
      PowerSeries.map (Polynomial.C : k →+* k[X]) a * PowerSeries.C (Polynomial.X ^ j) by
      simp [polynomialToSeries, Polynomial.eval₂_monomial, ← map_pow]]
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split <;> simp_all

private theorem polynomialToSeries_injective (k : Type u) [CommRing k] :
    Function.Injective (polynomialToSeries k) := by
  intro p q he
  apply Polynomial.ext
  intro i
  apply PowerSeries.ext
  intro n
  rw [← coeff_polynomialToSeries, ← coeff_polynomialToSeries, he]

private theorem polynomialToSeries_image (k : Type u) [CommRing k]
    (f : PowerSeries k[X]) :
    f ∈ Set.range (polynomialToSeries k) ↔
      ∃ D : ℕ, ∀ n : ℕ, (PowerSeries.coeff n f).natDegree ≤ D := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.natDegree, fun n => Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
    intro i hi
    rw [coeff_polynomialToSeries, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]
  · rintro ⟨D, hD⟩
    let p : (PowerSeries k)[X] :=
      ∑ i ∈ Finset.range (D + 1), Polynomial.monomial i
        (PowerSeries.mk fun n => (PowerSeries.coeff n f).coeff i)
    refine ⟨p, PowerSeries.ext fun n => Polynomial.ext fun i => ?_⟩
    rw [coeff_polynomialToSeries]
    by_cases hi : i ∈ Finset.range (D + 1)
    · simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi]
    · have hlt : D < i := by
        simpa [Nat.lt_succ_iff] using hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hD n).trans_lt hlt)]
      simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi]

end

section

open scoped BigOperators Polynomial
open PowerSeries

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
variable {d : ℕ}

private def divisionResidual
    (h : PowerSeries A) (e : Fin d → A) (q : A → A) (r : A → Fin d → k)
    (f : PowerSeries A) : ℕ → PowerSeries A
  | 0 => f
  | n + 1 =>
    let a := constantCoeff (divisionResidual h e q r f n)
    let g := divisionResidual h e q r f n - h * C (q a) -
      C (∑ i, algebraMap k A (r a i) * e i)
    mk (fun j => coeff (j + 1) g)

private theorem divisionResidual_step
    (h : PowerSeries A) (e : Fin d → A) (q : A → A) (r : A → Fin d → k)
    (hr : ∀ a, a = constantCoeff h * q a + ∑ i, algebraMap k A (r a i) * e i)
    (f : PowerSeries A) (n : ℕ) :
    let F := divisionResidual h e q r f
    F n = X * F (n + 1) + h * C (q (constantCoeff (F n))) +
      C (∑ i, algebraMap k A (r (constantCoeff (F n)) i) * e i) := by
  dsimp
  let a := constantCoeff (divisionResidual h e q r f n)
  let c := ∑ i, algebraMap k A (r a i) * e i
  let g := divisionResidual h e q r f n - h * C (q a) - C c
  have hg : constantCoeff g = 0 := by
    change constantCoeff (_ - _ - _) = _
    simp only [map_sub, map_mul, constantCoeff_C]
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr ((hr a).trans (add_comm _ _)))
  have hx : g = X * divisionResidual h e q r f (n + 1) := by
    conv_lhs => rw [eq_X_mul_shift_add_const g]
    rw [hg, map_zero, add_zero]
    rfl
  change divisionResidual h e q r f n = X * divisionResidual h e q r f (n + 1) +
    h * C (q a) + C c
  rw [← hx]
  dsimp only [g]
  abel

private theorem seriesHeadTail {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    mk (fun j => a (n + j)) = X * mk (fun j => a (n + 1 + j)) + C (a n) := by
  ext j
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ j => simp [coeff_succ_X_mul, coeff_mk, Nat.add_assoc, Nat.add_comm 1]

/-- Coefficientwise division lifts a finite set of generators of the special quotient. -/
private theorem divisionLift
    (h : PowerSeries A) (e : Fin d → A)
    (hr : ∀ a : A, ∃ (q : A) (r : Fin d → k),
      a = constantCoeff h * q + ∑ i, algebraMap k A (r i) * e i)
    (f : PowerSeries A) :
    ∃ (q : PowerSeries A) (r : Fin d → PowerSeries k),
      f = h * q + ∑ i, map (algebraMap k A) (r i) * C (e i) := by
  classical
  choose q r eq using hr
  let F := divisionResidual h e q r f
  let Q (n : ℕ) := mk fun j => q (constantCoeff (F (n+j)))
  let R (n : ℕ) (i : Fin d) := mk fun j => r (constantCoeff (F (n+j))) i
  let G (n : ℕ) := h * Q n + ∑ i, map (algebraMap k A) (R n i) * C (e i)
  have hG (n : ℕ) : G n = X * G (n+1) + h * C (q (constantCoeff (F n))) +
      C (∑ i, algebraMap k A (r (constantCoeff (F n)) i) * e i) := by
    have hQ : Q n = X * Q (n+1) + C (q (constantCoeff (F n))) :=
      seriesHeadTail (fun j => q (constantCoeff (F j))) n
    have hR (i : Fin d) : R n i = X * R (n+1) i + C (r (constantCoeff (F n)) i) :=
      seriesHeadTail (fun j => r (constantCoeff (F j)) i) n
    calc
      G n = h * (X * Q (n + 1) + C (q (constantCoeff (F n)))) +
          ∑ i, map (algebraMap k A) (X * R (n + 1) i + C (r (constantCoeff (F n)) i)) *
            C (e i) := by
        unfold G
        rw [← hQ]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [← hR]
      _ = _ := by
        simp only [G, map_add, map_mul, map_X, map_C, add_mul, mul_add,
          Finset.sum_add_distrib, ← mul_assoc, map_sum]
        ring_nf
        simp only [mul_assoc, Finset.mul_sum]
  have hF (n : ℕ) : F n = X * F (n+1) + h * C (q (constantCoeff (F n))) +
      C (∑ i, algebraMap k A (r (constantCoeff (F n)) i) * e i) :=
    divisionResidual_step h e q r eq f n
  have equalCoeff (j n : ℕ) : coeff j (F n) = coeff j (G n) := by
    induction j generalizing n with
    | zero =>
      rw [hF n, hG n]
      simp only [map_add, coeff_zero_X_mul, zero_add]
    | succ j ih =>
      rw [hF n, hG n]
      simp only [map_add, coeff_succ_X_mul, ih]
  exact ⟨Q 0, R 0, ext fun j => equalCoeff j 0⟩

end

section

open scoped Polynomial
open PowerSeries

variable {k : Type u} {A : Type v} [CommRing k] [Nontrivial k] [CommRing A] [Algebra k A]

private theorem liftMonicDivisor (h : PowerSeries A) (x : A) (p : k[X]) (hp : p.Monic)
    (hd : 0 < p.natDegree)
    (hr : ∀ a : A, ∃ (q : A) (r : Fin p.natDegree → k),
      a = constantCoeff h * q + ∑ i, algebraMap k A (r i) * x ^ i.val)
    (q₀ : A) (h₀ : p.eval₂ (algebraMap k A) x = constantCoeff h * q₀) :
    ∃ P : (PowerSeries k)[X], P.Monic ∧ P.map (constantCoeff (R := k)) = p ∧
      ∃ q : PowerSeries A, P.eval₂ (map (algebraMap k A)) (C x) = h * q := by
  let ev : (PowerSeries k)[X] →+* PowerSeries A :=
    Polynomial.eval₂RingHom (map (algebraMap k A)) (C x)
  let p' := p.map (C (R := k))
  have hc : (constantCoeff (R := A)).comp (ev.comp (Polynomial.mapRingHom (C (R := k)))) =
      Polynomial.eval₂RingHom (algebraMap k A) x := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ev]
    · simp [ev]
  have hzero : constantCoeff (ev p' - h * C q₀) = 0 := by
    rw [map_sub, map_mul, constantCoeff_C, sub_eq_zero]
    exact (DFunLike.congr_fun hc p).trans h₀
  let g := ev p' - h * C q₀
  let s := mk fun n => coeff (n + 1) g
  have hgs : g = PowerSeries.X * s := by
    conv_lhs => rw [eq_X_mul_shift_add_const g]
    rw [show constantCoeff g = 0 from hzero, map_zero, add_zero]
  obtain ⟨q, r, hs⟩ := divisionLift h (fun i : Fin p.natDegree => x ^ i.val) hr s
  let r' : (PowerSeries k)[X] :=
    ∑ i : Fin p.natDegree, Polynomial.C (PowerSeries.X * r i) * Polynomial.X ^ i.val
  have hre : ev r' = PowerSeries.X * ∑ i : Fin p.natDegree,
      map (algebraMap k A) (r i) * C (x ^ i.val) := by
    simp only [r', map_sum, map_mul, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, PowerSeries.map_X, Finset.mul_sum, mul_assoc, ← map_pow]
  have hrd : r'.natDegree < p.natDegree := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := p.natDegree - 1)
      fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_).trans_lt (by omega)
    exact Nat.le_sub_one_of_lt i.isLt
  have hpm : p'.Monic := hp.map _
  have hpd : p'.natDegree = p.natDegree := hp.natDegree_map _
  refine ⟨p' - r', hpm.sub_of_left (Polynomial.degree_lt_degree (hrd.trans_eq hpd.symm)), ?_, C q₀ + PowerSeries.X * q, ?_⟩
  · have hpmap : p'.map (constantCoeff (R := k)) = p := by
      simp [p', Polynomial.map_map, show (constantCoeff (R := k)).comp C = RingHom.id k by
        ext a; simp]
    rw [Polynomial.map_sub, hpmap]
    suffices he : (Polynomial.mapRingHom (constantCoeff (R := k))) r' = 0 by
      change p - (Polynomial.mapRingHom (constantCoeff (R := k))) r' = p
      rw [he, sub_zero]
    rw [show r' = ∑ i : Fin p.natDegree,
      Polynomial.C (PowerSeries.X * r i) * Polynomial.X ^ i.val from rfl, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    change Polynomial.map (constantCoeff (R := k)) (Polynomial.C (PowerSeries.X * r i)) * _ = 0
    rw [Polynomial.map_C, map_mul, constantCoeff_X, zero_mul, map_zero, zero_mul]
  · change ev (p' - r') = _
    rw [map_sub, hre]
    change ev p' - h * C q₀ = PowerSeries.X * s at hgs
    rw [hs, mul_add] at hgs
    calc
      ev p' - PowerSeries.X * ∑ i : Fin p.natDegree,
          map (algebraMap k A) (r i) * C (x ^ i.val) =
          h * C q₀ + PowerSeries.X * (h * q) := by
        linear_combination hgs
      _ = _ := by ring

end

section

private def tupleChartHom (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (i : Fin (d + 1)) (hi : IsUnit (x i)) :
    coordAway k i →+* R :=
  (Localization.awayLift (tupleEval k d x) (MvPolynomial.X i) (by
    simpa [tupleEval] using hi)).comp (algebraMap _ _)

set_option maxHeartbeats 1200000 in
private theorem affineTuple_chart (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    (i : Fin (d + 1)) (hi : IsUnit (x i)) :
    affineTuple k d x hx =
      Spec.map (CommRingCat.ofHom (tupleChartHom k d x i hi)) ≫
      Proj.awayι _ (MvPolynomial.X i) (coord_mem k i) Nat.zero_lt_one := by
  let X := Spec (.of R)
  let t := (MvPolynomial.X i : MvPolynomial (Fin (d+1)) k)
  let f := ((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x)
  let V := X.basicOpen (f t)
  let U := Proj.basicOpen (polyGrading k (Fin (d+1))) t
  let m := affineTuple k d x hx
  have hpre : m ⁻¹ᵁ U = V :=
    Proj.fromOfGlobalSections_preimage_basicOpen _ f _ Nat.zero_lt_one (coord_mem k i)
  have hV : V = ⊤ := by
    change X.basicOpen (f t) = ⊤
    rw [show f t = (Scheme.ΓSpecIso (.of R)).inv (x i) by simp [f,t,tupleEval]]
    rw [basicOpen_eq_of_affine (R := .of R)]
    apply top_unique
    intro z _
    change x i ∉ z.asIdeal
    intro hz
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hi)
  have hf : V.ι ≫ m = Proj.toBasicOpenOfGlobalSections (polyGrading k (Fin (d+1))) f rfl
      Nat.zero_lt_one (coord_mem k i) ≫ U.ι := by
    rw [← Scheme.Hom.resLE_comp_ι m hpre.ge]
    congr 1
    exact Proj.fromOfGlobalSections_resLE _ f _ Nat.zero_lt_one (coord_mem k i)
  have hIso : IsIso V.ι := by
    rw [hV, ← Scheme.topIso_hom]
    infer_instance
  let ΓR := (Scheme.ΓSpecIso (.of R)).hom
  have hunit : IsUnit (ΓR (f t)) := by
    have he : ΓR (f t) = x i := by simp [ΓR, f, t, tupleEval]
    rwa [he]
  let L := Localization.Away (f t)
  let b := Localization.awayLift ΓR.hom (f t) hunit
  let e : (Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen (f t)
  let a : V.toScheme ⟶ Spec (.of L) :=
    (X.isoOfEq (X.toSpecΓ_preimage_basicOpen (f t))).inv ≫ X.toSpecΓ ∣_ e ≫
      (basicOpenIsoSpecAway (f t)).hom
  have ha : V.ι ≫ Spec.map (CommRingCat.ofHom b) = a := by
    apply (cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)))).mp
    rw [Category.assoc, ← Spec.map_comp]
    have hb : b.comp (algebraMap Γ(X, ⊤) L) = ΓR.hom :=
      IsLocalization.Away.lift_comp _ _
    rw [show CommRingCat.ofHom (algebraMap Γ(X, ⊤) L) ≫ CommRingCat.ofHom b = ΓR
      from CommRingCat.hom_ext hb]
    rw [show Spec.map ΓR = X.toSpecΓ from SpecMap_ΓSpecIso_hom _]
    have hloc : (basicOpenIsoSpecAway (R := Γ(X, ⊤)) (f t)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)) = e.ι :=
      basicOpenIsoSpecAway_hom_SpecMap (f t)
    simp only [a, Category.assoc, hloc, morphismRestrict_ι]
    simpa only [Category.assoc] using congrArg
      (fun q : V.toScheme ⟶ X => q ≫ X.toSpecΓ)
      (Scheme.isoOfEq_inv_ι X (X.toSpecΓ_preimage_basicOpen (f t))).symm
  let g : Localization.Away t →+* L := IsLocalization.map (M := Submonoid.powers t)
    (T := Submonoid.powers (f t)) L f (by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  let h := Localization.awayLift (tupleEval k d x) t (by simpa [t, tupleEval] using hi)
  have he : b.comp g = h := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    rw [RingHom.comp_assoc, IsLocalization.map_comp, ← RingHom.comp_assoc,
      IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, f, ΓR]
    exact congrArg (fun w : CommRingCat.of R ⟶ CommRingCat.of R => w (tupleEval k d x z))
      (Scheme.ΓSpecIso (.of R)).inv_hom_id
  apply (cancel_epi V.ι).1
  change V.ι ≫ m = _
  rw [hf]
  change (a ≫ Spec.map (CommRingCat.ofHom (g.comp (algebraMap _ _))) ≫
    (Proj.basicOpenIsoSpec _ t (coord_mem k i) Nat.zero_lt_one).inv) ≫ U.ι = _
  have hU : (Proj.basicOpenIsoSpec _ t (coord_mem k i) Nat.zero_lt_one).inv ≫ U.ι =
      Proj.awayι _ t (coord_mem k i) Nat.zero_lt_one :=
    Proj.basicOpenIsoSpec_inv_ι _ _ _ _
  rw [Category.assoc _ _ U.ι, Category.assoc _ _ U.ι, hU]
  have hring : CommRingCat.ofHom (g.comp (algebraMap _ _)) ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom (tupleChartHom k d x i hi) :=
    CommRingCat.hom_ext (show b.comp (g.comp (algebraMap _ _)) = h.comp (algebraMap _ _) by
      rw [← RingHom.comp_assoc, he])
  rw [← ha]
  simp only [Category.assoc, ← Spec.map_comp_assoc]
  change V.ι ≫ Spec.map (CommRingCat.ofHom (g.comp (algebraMap (coordAway k i) _)) ≫
    CommRingCat.ofHom b) ≫ _ = _
  rw [hring]
  rfl

set_option maxHeartbeats 1200000 in
private theorem affineTuple_comp_chart (k : Type u) [Field k] {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    (φ : R →ₐ[k] S)
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    (i : Fin (d + 1)) (hi : IsUnit (φ (x i))) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ affineTuple k d x hx =
      Spec.map (CommRingCat.ofHom (tupleChartHom k d (φ ∘ x) i hi)) ≫
      Proj.awayι _ (MvPolynomial.X i) (coord_mem k i) Nat.zero_lt_one := by
  let X := Spec (.of R)
  let t := (MvPolynomial.X i : MvPolynomial (Fin (d+1)) k)
  let f := ((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x)
  let V := X.basicOpen (f t)
  let U := Proj.basicOpen (polyGrading k (Fin (d+1))) t
  let m := affineTuple k d x hx
  have hpre : m ⁻¹ᵁ U = V :=
    Proj.fromOfGlobalSections_preimage_basicOpen _ f _ Nat.zero_lt_one (coord_mem k i)
  have hf : V.ι ≫ m = Proj.toBasicOpenOfGlobalSections (polyGrading k (Fin (d+1))) f rfl
      Nat.zero_lt_one (coord_mem k i) ≫ U.ι := by
    rw [← Scheme.Hom.resLE_comp_ι m hpre.ge]
    congr 1
    exact Proj.fromOfGlobalSections_resLE _ f _ Nat.zero_lt_one (coord_mem k i)
  let ΓR := (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ.toRingHom
  have hunit : IsUnit (ΓR (f t)) := by
    have he : ΓR (f t) = φ (x i) := by simp [ΓR, f, t, tupleEval]
    rwa [he]
  let L := Localization.Away (f t)
  let b := Localization.awayLift ΓR.hom (f t) hunit
  let e : (Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen (f t)
  let a : V.toScheme ⟶ Spec (.of L) :=
    (X.isoOfEq (X.toSpecΓ_preimage_basicOpen (f t))).inv ≫ X.toSpecΓ ∣_ e ≫
      (basicOpenIsoSpecAway (f t)).hom
  let ℓ := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))
  have ha : a ≫ ℓ = V.ι ≫ X.toSpecΓ := by
    have hloc : (basicOpenIsoSpecAway (R := Γ(X, ⊤)) (f t)).hom ≫ ℓ = e.ι :=
      basicOpenIsoSpecAway_hom_SpecMap (f t)
    simp only [a, Category.assoc, hloc, morphismRestrict_ι]
    simpa only [Category.assoc] using congrArg
      (fun q : V.toScheme ⟶ X => q ≫ X.toSpecΓ)
      (Scheme.isoOfEq_inv_ι X (X.toSpecΓ_preimage_basicOpen (f t)))
  letI : IsIso a := by
    dsimp [a, X]
    infer_instance
  let q' : Spec (.of S) ⟶ V.toScheme := Spec.map (CommRingCat.ofHom b) ≫ inv a
  have hq'a : q' ≫ a = Spec.map (CommRingCat.ofHom b) := by simp [q']
  have hq' : q' ≫ V.ι = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    letI : IsIso X.toSpecΓ := inferInstanceAs (IsIso (Spec (.of R)).toSpecΓ)
    apply (cancel_mono X.toSpecΓ).mp
    rw [Category.assoc, ← ha, ← Category.assoc, hq'a, ← Spec.map_comp]
    have hb : b.comp (algebraMap Γ(X, ⊤) L) = ΓR.hom :=
      IsLocalization.Away.lift_comp _ _
    rw [show CommRingCat.ofHom (algebraMap Γ(X, ⊤) L) ≫ CommRingCat.ofHom b = ΓR
      from CommRingCat.hom_ext hb]
    change Spec.map ((Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ.toRingHom) = _
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom]
  let g : Localization.Away t →+* L := IsLocalization.map (M := Submonoid.powers t)
    (T := Submonoid.powers (f t)) L f (by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  let h := Localization.awayLift (tupleEval k d (φ ∘ x)) t
    (by simpa [t, tupleEval] using hi)
  have he : b.comp g = h := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    rw [RingHom.comp_assoc, IsLocalization.map_comp, ← RingHom.comp_assoc,
      IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
    apply MvPolynomial.ringHom_ext
    · intro z
      change φ ((Scheme.ΓSpecIso (.of R)).hom (f (MvPolynomial.C z))) = _
      simp [f, tupleEval, AlgHom.commutes]
    · intro j
      change φ ((Scheme.ΓSpecIso (.of R)).hom (f (MvPolynomial.X j))) = _
      simp [f, tupleEval]
  rw [← hq', Category.assoc, hf]
  change q' ≫ (a ≫ Spec.map (CommRingCat.ofHom (g.comp (algebraMap _ _))) ≫
    (Proj.basicOpenIsoSpec _ t (coord_mem k i) Nat.zero_lt_one).inv) ≫ U.ι = _
  have hU : (Proj.basicOpenIsoSpec _ t (coord_mem k i) Nat.zero_lt_one).inv ≫ U.ι =
      Proj.awayι _ t (coord_mem k i) Nat.zero_lt_one :=
    Proj.basicOpenIsoSpec_inv_ι _ _ _ _
  rw [Category.assoc _ _ U.ι, Category.assoc _ _ U.ι, hU]
  have hring : CommRingCat.ofHom (g.comp (algebraMap _ _)) ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom (tupleChartHom k d (φ ∘ x) i hi) :=
    CommRingCat.hom_ext (show b.comp (g.comp (algebraMap _ _)) = h.comp (algebraMap _ _) by
      rw [← RingHom.comp_assoc, he])
  rw [← Category.assoc q' a, hq'a, ← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom (g.comp (algebraMap (coordAway k i) _)) ≫
    CommRingCat.ofHom b) ≫ _ = _
  rw [hring]

private theorem affineTuple_natural_of_unit (k : Type u) [Field k]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (φ : R →ₐ[k] S) (d : ℕ) (x : Fin (d + 1) → R)
    (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range (φ ∘ x)) = ⊤)
    (i : Fin (d + 1)) (hi : IsUnit (φ (x i))) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ affineTuple k d x hx =
      affineTuple k d (φ ∘ x) hy := by
  rw [affineTuple_comp_chart k φ d x hx i hi, affineTuple_chart k d (φ ∘ x) hy i hi]

private theorem tupleChartHom_mk (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (i : Fin (d + 1))
    (v : R) (hv : x i * v = 1) (n : ℕ) (p : MvPolynomial (Fin (d + 1)) k)
    (hp : p ∈ polyGrading k (Fin (d + 1)) (n • 1)) :
    tupleChartHom k d x i (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)
        (Away.mk _ (coord_mem k i) n p hp) =
      tupleEval k d x p * v ^ n := by
  change Localization.awayLift (tupleEval k d x) (MvPolynomial.X i)
    (isUnit_iff_exists_inv.mpr ⟨v, by simpa [tupleEval] using hv⟩)
    (Away.mk _ (coord_mem k i) n p hp).val = _
  rw [Away.val_mk]
  exact Localization.awayLift_mk (tupleEval k d x) (MvPolynomial.X i) p v
    (by simpa [tupleEval] using hv) n

private theorem tupleChartHom_const (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (i : Fin (d + 1))
    (hi : IsUnit (x i)) (r : k) :
    tupleChartHom k d x i hi
        (algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ r)) =
      algebraMap k R r := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hi
  change tupleChartHom k d x i hi
    (Away.mk _ (coord_mem k i) 0 (projConstants k _ r).val _) = _
  calc
    _ = tupleEval k d x (projConstants k (Fin (d + 1)) r).val * v ^ 0 :=
      tupleChartHom_mk k d x i v hv 0 _ _
    _ = _ := by rw [projConstants_apply]; simp [tupleEval]

private theorem tupleChartHom_ratio (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (i r : Fin (d + 1))
    (v : R) (hv : x i * v = 1) :
    tupleChartHom k d x i (isUnit_iff_exists_inv.mpr ⟨v, hv⟩) (coordRatio k i r) =
      x r * v := by
  rw [coordRatio, tupleChartHom_mk k d x i v hv]
  simp [tupleEval]

private theorem tupleChartHom_scale (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x y : Fin (d + 1) → R) (u : Rˣ)
    (h : ∀ j, y j = (u : R) * x j) (i : Fin (d + 1))
    (hx : IsUnit (x i)) (hy : IsUnit (y i)) :
    tupleChartHom k d x i hx = tupleChartHom k d y i hy := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hx
  have hw : y i * (↑u⁻¹ * v) = 1 := by
    rw [h i, mul_mul_mul_comm, Units.mul_inv, one_mul, hv]
  apply RingHom.ext
  intro a
  obtain ⟨p, rfl⟩ := coordFromPoly_surj k i a
  change ((tupleChartHom k d x i hx).comp (coordFromPoly k i)) p =
    ((tupleChartHom k d y i hy).comp (coordFromPoly k i)) p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, coordFromPoly, MvPolynomial.eval₂Hom_C, tupleChartHom_const]
  · intro j
    simp only [RingHom.comp_apply, coordFromPoly, MvPolynomial.eval₂Hom_X']
    rw [tupleChartHom_ratio k d x i j.1 v hv, tupleChartHom_ratio k d y i j.1 _ hw,
      h j.1, mul_mul_mul_comm, Units.mul_inv, one_mul]
end

private theorem descend_openCover {X Y Z : Scheme.{u}} (q : X ⟶ Y)
    (𝒰 : Y.OpenCover) (f : X ⟶ Z)
    (hflat : ∀ i, Flat (pullback.snd q (𝒰.f i)))
    (hsurj : ∀ i, Surjective (pullback.snd q (𝒰.f i)))
    (hloc : ∀ i, ∃ g : 𝒰.X i ⟶ Z,
      pullback.snd q (𝒰.f i) ≫ g = pullback.fst q (𝒰.f i) ≫ f) :
    ∃! g : Y ⟶ Z, q ≫ g = f := by
  choose u hu using hloc
  have huv (i j : 𝒰.I₀) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ u i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ u j := by
    let P := pullback (𝒰.f i) (𝒰.f j)
    let pᵢ : P ⟶ 𝒰.X i := pullback.fst _ _
    let pⱼ : P ⟶ 𝒰.X j := pullback.snd _ _
    let Qi := pullback q (𝒰.f i)
    let Qj := pullback q (𝒰.f j)
    let qᵢ : Qi ⟶ 𝒰.X i := pullback.snd _ _
    let qⱼ : Qj ⟶ 𝒰.X j := pullback.snd _ _
    haveI : Flat qᵢ := hflat i
    haveI : Surjective qᵢ := hsurj i
    let R := pullback qᵢ pᵢ
    let t : R ⟶ P := pullback.snd _ _
    let rᵢ : R ⟶ Qi := pullback.fst _ _
    let a : R ⟶ X := rᵢ ≫ pullback.fst _ _
    have hi : rᵢ ≫ qᵢ = t ≫ pᵢ := pullback.condition
    have ha : a ≫ q = (t ≫ pⱼ) ≫ 𝒰.f j := by
      dsimp only [a]
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (rᵢ ≫ qᵢ) ≫ 𝒰.f i = _
      rw [hi, Category.assoc, pullback.condition, ← Category.assoc]
    let rⱼ : R ⟶ Qj := pullback.lift a (t ≫ pⱼ) ha
    have hj : rⱼ ≫ qⱼ = t ≫ pⱼ := pullback.lift_snd _ _ _
    haveI : Epi t := Flat.epi_of_flat_of_surjective _
    change pᵢ ≫ u i = pⱼ ≫ u j
    apply (cancel_epi t).mp
    rw [← Category.assoc, ← Category.assoc, ← hi, ← hj, Category.assoc, Category.assoc, hu, hu,
      pullback.lift_fst_assoc]
    rfl
  let g := 𝒰.glueMorphisms u huv
  have hg (i : 𝒰.I₀) : 𝒰.f i ≫ g = u i := 𝒰.ι_glueMorphisms _ _ _
  refine ⟨g, ?_, ?_⟩
  · apply Scheme.Cover.hom_ext (𝒰.pullback₁ q)
    intro i
    change 𝒰.I₀ at i
    change pullback.fst q (𝒰.f i) ≫ q ≫ g = pullback.fst q (𝒰.f i) ≫ f
    rw [← Category.assoc, pullback.condition, Category.assoc, hg, hu]
  · intro g' hg'
    apply Scheme.Cover.hom_ext 𝒰
    intro i
    rw [hg]
    haveI : Flat (pullback.snd q (𝒰.f i)) := hflat i
    haveI : Surjective (pullback.snd q (𝒰.f i)) := hsurj i
    haveI : Epi (pullback.snd q (𝒰.f i)) := Flat.epi_of_flat_of_surjective _
    apply (cancel_epi (pullback.snd q (𝒰.f i))).mp
    rw [← Category.assoc, ← pullback.condition, Category.assoc, hg', hu]

section

open scoped Polynomial

private theorem relativeLinePoint_natural (k : Type u) [Field k]
    {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    [Algebra k A] [Algebra k R] [Algebra k S]
    (x : R) (b : A →ₐ[k] R) (f : R →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ relativeLinePoint k x b =
      relativeLinePoint k (f x) (f.comp b) := by
  apply pullback.hom_ext
  · simp only [relativeLinePoint, Category.assoc, pullback.lift_fst]
    have h : f ∘ (![1, x] : Fin 2 → R) = ![1, f x] := by
      funext i
      fin_cases i <;> simp
    have hi : IsUnit (f (![1, x] (0 : Fin 2))) := by simp
    rw [affineTuple_natural_of_unit k f 1 _ _ (affineTuple_span_of_unit hi) 0 hi]
    congr 1
  · simp only [relativeLinePoint, Category.assoc, pullback.lift_snd, ← Spec.map_comp]
    rfl

private theorem seriesIdeal_eq_ker_constantCoeff (k : Type u) [Field k] :
    seriesIdeal k = RingHom.ker (PowerSeries.constantCoeff (R := k)) := by
  ext x
  rw [seriesIdeal, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]

private def seriesQuotientZero (k : Type u) [Field k] : seriesQuotient k 0 ≃ₐ[k] k :=
  let f : PowerSeries k →ₐ[k] k :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun x => by
        change PowerSeries.constantCoeff (algebraMap k (PowerSeries k) x) = _
        rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
  (Ideal.quotientEquivAlgOfEq k
    (show (seriesIdeal k) ^ (0 + 1) = RingHom.ker f.toRingHom by
      rw [Nat.zero_add, pow_one]
      exact seriesIdeal_eq_ker_constantCoeff k)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f)
      (fun x => ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩))

private def relativeLineOverField (k : Type u) [Field k] :
    relativeLine k k ≅ (projectiveSpace k 1).left where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (projectiveSpace k 1).hom (by
    change 𝟙 _ ≫ _ = _ ≫ Spec.map (𝟙 (CommRingCat.of k))
    simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      simpa using (pullback.condition (f := (projectiveSpace k 1).hom)
        (g := Spec.map (𝟙 (CommRingCat.of k))))
  inv_hom_id := pullback.lift_fst _ _ _

private def algebraicPoint (k : Type u) [Field k] {R : Type u}
    [CommRing R] [Algebra k R] (r : R) :
    Spec (.of R) ⟶ (projectiveSpace k 1).left :=
  affineTuple k 1 ![1, r] (affineTuple_span_of_unit (i := 0) isUnit_one)

private theorem algebraicPoint_natural (k : Type u) [Field k]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (x : R) (f : R →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ algebraicPoint k x =
      algebraicPoint k (f x) := by
  have h : f ∘ (![1, x] : Fin 2 → R) = ![1, f x] := by
    funext i
    fin_cases i <;> simp
  unfold algebraicPoint
  have hi : IsUnit (f (![1, x] (0 : Fin 2))) := by simp
  rw [affineTuple_natural_of_unit k f 1 _ _ (affineTuple_span_of_unit hi) 0 hi]
  congr 1

private def directionalPair (k : Type u) [Field k]
    {A : Type u} [CommRing A] [Algebra k A] (x : A) :
    relativeLine k A ⟶ linePair k :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ algebraicPoint k x) (by
    change _ = pullback.snd _ _ ≫ algebraicPoint k x ≫ (projectiveSpace k 1).hom
    rw [algebraicPoint, affineTuple_over, pullback.condition])

private theorem directionalPair_changeBase (k : Type u) [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (x : A) (f : A →ₐ[k] B) :
    relativeLineMap k f ≫ directionalPair k x = directionalPair k (f x) := by
  let C := projectiveSpace k 1
  let p₁ : linePair k ⟶ C.left := pullback.fst C.hom C.hom
  let p₂ : linePair k ⟶ C.left := pullback.snd C.hom C.hom
  have hf₁ {T : Type u} [CommRing T] [Algebra k T] (y : T) :
      directionalPair k y ≫ p₁ = pullback.fst C.hom (Spec.map (CommRingCat.ofHom (algebraMap k T))) :=
    pullback.lift_fst _ _ _
  have hf₂ {T : Type u} [CommRing T] [Algebra k T] (y : T) :
      directionalPair k y ≫ p₂ =
        pullback.snd C.hom (Spec.map (CommRingCat.ofHom (algebraMap k T))) ≫ algebraicPoint k y :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ p₁ = _ ≫ p₁
    rw [Category.assoc, hf₁, hf₁]
    exact pullback.lift_fst _ _ _
  · change (_ ≫ _) ≫ p₂ = _ ≫ p₂
    rw [Category.assoc, hf₂, hf₂, ← Category.assoc]
    have hg : relativeLineMap k f ≫
        pullback.snd C.hom (Spec.map (CommRingCat.ofHom (algebraMap k A))) =
          pullback.snd C.hom (Spec.map (CommRingCat.ofHom (algebraMap k B))) ≫
            Spec.map (CommRingCat.ofHom f.toRingHom) := pullback.lift_snd _ _ _
    rw [hg, Category.assoc, algebraicPoint_natural]

private def directionalPairLegs (k : Type u) [Field k] :
    directionalDiagram k ⟶ (Functor.const ℕ).obj (linePair k) where
  app n := directionalPair k (seriesReduce k n PowerSeries.X)
  naturality m n a := by
    change relativeLineMap k (seriesChange k a.le) ≫
      directionalPair k (seriesReduce k n PowerSeries.X) =
      directionalPair k (seriesReduce k m PowerSeries.X) ≫ 𝟙 _
    rw [directionalPair_changeBase, Category.comp_id]
    exact congrArg (directionalPair k) (DFunLike.congr_fun (seriesChange_reduce k a.le) _)

private theorem directionalPairLegs_comp (k : Type u) [Field k] (n : ℕ) :
    (directionalCocone k).ι.app n ≫ directionalPair k (PowerSeries.X : PowerSeries k) =
      (directionalPairLegs k).app n :=
  directionalPair_changeBase k PowerSeries.X (seriesReduce k n)

private def relativeLinePolynomialPoint (k : Type u) [Field k]
    {A R : Type u} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (f : A[X] →ₐ[k] R) : Spec (.of R) ⟶ relativeLine k A :=
  relativeLinePoint k (f Polynomial.X) (f.comp (IsScalarTower.toAlgHom k A A[X]))

private theorem relativeLinePolynomialPoint_comp (k : Type u) [Field k]
    {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    [Algebra k A] [Algebra k R] [Algebra k S]
    (f : A[X] →ₐ[k] R) (g : R →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ relativeLinePolynomialPoint k f =
      relativeLinePolynomialPoint k (g.comp f) :=
  relativeLinePoint_natural k _ _ _

private theorem relativeLinePolynomialPoint_changeBase (k : Type u) [Field k]
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra k A] [Algebra k B] [Algebra k R]
    (f : B[X] →ₐ[k] R) (g : A →ₐ[k] B) :
    relativeLinePolynomialPoint k f ≫ relativeLineMap k g =
      relativeLinePolynomialPoint k (f.comp (Polynomial.mapAlgHom g)) := by
  rw [relativeLinePolynomialPoint, relativeLinePoint_changeBase]
  have hx : (f.comp (Polynomial.mapAlgHom g)) Polynomial.X = f Polynomial.X :=
    congrArg f (Polynomial.map_X g.toRingHom)
  have hc : (f.comp (IsScalarTower.toAlgHom k B B[X])).comp g =
      (f.comp (Polynomial.mapAlgHom g)).comp (IsScalarTower.toAlgHom k A A[X]) := by
    ext x
    change f (Polynomial.C (g x)) = f (Polynomial.map g.toRingHom (Polynomial.C x))
    rw [Polynomial.map_C]
    rfl
  rw [relativeLinePolynomialPoint, hx, hc]

private theorem relativeLineMap_id (k : Type u) [Field k] (A : Type u) [CommRing A]
    [Algebra k A] : relativeLineMap k (AlgHom.id k A) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [relativeLineMap]
  · simp only [relativeLineMap, pullback.lift_snd, Category.id_comp]
    change pullback.snd _ _ ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]

private def relativeLineIso (k : Type u) [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) : relativeLine k B ≅ relativeLine k A where
  hom := relativeLineMap k e.toAlgHom
  inv := relativeLineMap k e.symm.toAlgHom
  hom_inv_id := by
    rw [relativeLineMap_comp]
    exact (congrArg (relativeLineMap k) (AlgHom.ext e.apply_symm_apply)).trans
      (relativeLineMap_id k B)
  inv_hom_id := by
    rw [relativeLineMap_comp]
    exact (congrArg (relativeLineMap k) (AlgHom.ext e.symm_apply_apply)).trans
      (relativeLineMap_id k A)

private def directionalZeroIso (k : Type u) [Field k] :
    (directionalDiagram k).obj 0 ≅ (projectiveSpace k 1).left :=
  relativeLineIso k (seriesQuotientZero k).symm ≪≫ relativeLineOverField k

end

section

private abbrev coordChart (k : Type u) [Field k] (d : ℕ) (i : Fin (d + 1)) :
    Spec (.of (coordAway k i)) ⟶ (projectiveSpace k d).left :=
  (coordCover k d).f i

private def chartTuple (k : Type u) [Field k] {R : Type u} [CommRing R]
    (d : ℕ) (i : Fin (d + 1)) (f : coordAway k i →+* R) (j : Fin (d + 1)) :=
  f (coordRatio k i j)

private theorem chartTuple_one (k : Type u) [Field k] {R : Type u} [CommRing R]
    (d : ℕ) (i : Fin (d + 1)) (f : coordAway k i →+* R) :
    chartTuple k d i f i = 1 := by
  rw [chartTuple, coordRatio_self, map_one]

private theorem coordRing_hom_ext (k : Type u) [Field k] {R : Type u} [CommRing R]
    (d : ℕ) (i : Fin (d + 1)) (f g : coordAway k i →+* R)
    (hc : ∀ c, f (algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ c)) =
      g (algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ c)))
    (hX : ∀ r, f (coordRatio k i r) = g (coordRatio k i r)) : f = g := by
  have h : f.comp (coordFromPoly k i) = g.comp (coordFromPoly k i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [coordFromPoly] using hc c
    · intro r
      simpa [coordFromPoly] using hX r.1
  exact RingHom.ext fun x => by
    obtain ⟨p, rfl⟩ := coordFromPoly_surj k i x
    exact DFunLike.congr_fun h p

private theorem chartTuple_map (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (i : Fin (d + 1)) (f : coordAway k i →+* R)
    (hf : ∀ c, f (algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ c)) =
      algebraMap k R c) :
    affineTuple k d (chartTuple k d i f)
        (affineTuple_span_of_unit (i := i) (by rw [chartTuple_one]; exact isUnit_one)) =
      Spec.map (CommRingCat.ofHom f) ≫ coordChart k d i := by
  let x := chartTuple k d i f
  have hxi : x i = 1 := chartTuple_one k d i f
  have hu : x i * 1 = 1 := by simpa using hxi
  rw [affineTuple_chart k d x _ i (isUnit_iff_exists_inv.mpr ⟨1, hu⟩)]
  congr 2
  apply CommRingCat.hom_ext
  apply coordRing_hom_ext
  · intro c
    change tupleChartHom k d x i (isUnit_iff_exists_inv.mpr ⟨1, hu⟩) _ = f _
    rw [tupleChartHom_const, hf]
  · intro j
    change tupleChartHom k d x i (isUnit_iff_exists_inv.mpr ⟨1, hu⟩) (coordRatio k i j) = f _
    rw [tupleChartHom_ratio k d x i j 1 hu, mul_one]
    rfl

private theorem affineTuple_unit_of_factors (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R] (d : ℕ) (x : Fin (d + 1) → R)
    (hx : Ideal.span (Set.range x) = ⊤) (i : Fin (d + 1))
    (g : Spec (.of R) ⟶ Spec (.of (coordAway k i)))
    (h : affineTuple k d x hx = g ≫ coordChart k d i) : IsUnit (x i) := by
  letI : IsOpenImmersion (coordChart k d i) := (coordCover k d).map_prop i
  have ht : affineTuple k d x hx ⁻¹ᵁ Proj.basicOpen (polyGrading k _) (MvPolynomial.X i) = ⊤ := by
    rw [h]
    change g ⁻¹ᵁ (coordChart k d i ⁻¹ᵁ Proj.basicOpen (polyGrading k _) (MvPolynomial.X i)) = ⊤
    have htop : coordChart k d i ⁻¹ᵁ
        Proj.basicOpen (polyGrading k _) (MvPolynomial.X i) = ⊤ := by
      apply top_unique
      intro z _
      have hmem : coordChart k d i z ∈ (coordChart k d i).opensRange := ⟨z, rfl⟩
      rw [show (coordChart k d i).opensRange = _ from Proj.opensRange_awayι _ _ _ _] at hmem
      exact hmem
    simp [htop]
  rw [affineTuple_preimage, basicOpen_eq_of_affine] at ht
  have hle : PrimeSpectrum.basicOpen (1 : R) ≤ PrimeSpectrum.basicOpen (x i) := by
    rw [ht]
    exact le_top
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp hle)
  exact Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr (by simpa using hn))

private theorem affineTuple_scale (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x y : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (u : Rˣ) (h : ∀ j, y j = (u : R) * x j)
    (i : Fin (d + 1)) (hi : IsUnit (x i)) :
    affineTuple k d x hx = affineTuple k d y hy := by
  have hi' : IsUnit (y i) := h i ▸ u.isUnit.mul hi
  rw [affineTuple_chart k d x hx i hi, affineTuple_chart k d y hy i hi',
    tupleChartHom_scale k d x y u h i hi hi']

private theorem chartTuple_proportional (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R] (d : ℕ) (i j : Fin (d + 1))
    (f : coordAway k i →+* R) (g : coordAway k j →+* R)
    (hf : ∀ c, f (algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ c)) =
      algebraMap k R c)
    (hg : ∀ c, g (algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ c)) =
      algebraMap k R c)
    (h : Spec.map (CommRingCat.ofHom f) ≫ coordChart k d i =
      Spec.map (CommRingCat.ofHom g) ≫ coordChart k d j) :
    ∃ (u : Rˣ), ∀ r, chartTuple k d j g r =
      (u : R) * chartTuple k d i f r := by
  let x := chartTuple k d i f
  let y := chartTuple k d j g
  have hxi : x i = 1 := chartTuple_one k d i f
  have hyj : y j = 1 := chartTuple_one k d j g
  have hx : Ideal.span (Set.range x) = ⊤ :=
    affineTuple_span_of_unit (i := i) (by rw [hxi]; exact isUnit_one)
  have hy : Ideal.span (Set.range y) = ⊤ :=
    affineTuple_span_of_unit (i := j) (by rw [hyj]; exact isUnit_one)
  have hyi : IsUnit (y i) := affineTuple_unit_of_factors k d y hy i
    (Spec.map (CommRingCat.ofHom f)) ((chartTuple_map k d j g hg).trans h.symm)
  have hv : y i * ↑hyi.unit⁻¹ = 1 :=
    (congrArg (fun r : R => r * ↑hyi.unit⁻¹) hyi.unit_spec.symm).trans (Units.mul_inv _)
  have he : tupleChartHom k d y i (isUnit_iff_exists_inv.mpr ⟨↑hyi.unit⁻¹, hv⟩) = f := by
    have he' : Spec.map (CommRingCat.ofHom
          (tupleChartHom k d y i (isUnit_iff_exists_inv.mpr ⟨↑hyi.unit⁻¹, hv⟩))) ≫ coordChart k d i =
        Spec.map (CommRingCat.ofHom f) ≫ coordChart k d i := by
      exact (affineTuple_chart k d y hy i
        (isUnit_iff_exists_inv.mpr ⟨↑hyi.unit⁻¹, hv⟩)).symm.trans
        ((chartTuple_map k d j g hg).trans h.symm)
    letI : IsOpenImmersion (coordChart k d i) := (coordCover k d).map_prop i
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp he'))
  refine ⟨hyi.unit, fun r => ?_⟩
  change y r = ↑hyi.unit * x r
  have hr := DFunLike.congr_fun he (coordRatio k i r)
  rw [tupleChartHom_ratio k d y i r _ hv] at hr
  change y r * ↑hyi.unit⁻¹ = x r at hr
  rw [← hr, mul_left_comm, Units.mul_inv, mul_one]

end

noncomputable section

private def specRingHom {R S : Type u} [CommRing R] [CommRing S]
    (f : Spec (.of S) ⟶ Spec (.of R)) : R →+* S :=
  (Scheme.Spec.preimage f).unop.hom

private theorem specRingHom_specMap {R S : Type u} [CommRing R] [CommRing S]
    (f : Spec (.of S) ⟶ Spec (.of R)) :
    Spec.map (CommRingCat.ofHom (specRingHom f)) = f :=
  Scheme.Spec.map_preimage f

private def specAlgHom (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : Spec (.of S) ⟶ Spec (.of R))
    (h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap k S))) : R →ₐ[k] S where
  toRingHom := specRingHom f
  commutes' c := by
    rw [← specRingHom_specMap f, ← Spec.map_comp] at h
    exact congrArg (fun a : CommRingCat.of k ⟶ CommRingCat.of S => a c) (Spec.map_injective h)

private def pairChartIso (k : Type u) [Field k] (i j : Fin 2) :
    letI := coordAlgebra k i
    letI := coordAlgebra k j
    (linePairCover k).X (i, j) ≅ Spec (.of (coordAway k i ⊗[k] coordAway k j)) := by
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  change pullback ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
    ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) ≅ _
  exact pullback.congrHom (coordCover_base k 1 i) (coordCover_base k 1 j) ≪≫
    pullbackSpecIso k _ _

private theorem linePairCoverIso_hom_left (k : Type u) [Field k] (i j : Fin 2) :
    letI := coordAlgebra k i
    letI := coordAlgebra k j
    (pairChartIso k i j).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := coordAway k i) (B := coordAway k j)).toRingHom) =
      pullback.fst ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
        ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) := by
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  have hb : (pullbackSpecIso k (coordAway k i) (coordAway k j)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := coordAway k i) (B := coordAway k j)).toRingHom) =
      pullback.fst _ _ := pullbackSpecIso_hom_fst k (coordAway k i) (coordAway k j)
  change (pullback.congrHom (coordCover_base k 1 i) (coordCover_base k 1 j)).hom ≫
    (pullbackSpecIso k (coordAway k i) (coordAway k j)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k) 
        (A := coordAway k i) (B := coordAway k j)).toRingHom) = _
  refine (congrArg (_ ≫ ·) hb).trans ?_
  exact pullback.lift_fst _ _ _ |>.trans (by simp <;> rfl)

private theorem linePairCoverIso_hom_right (k : Type u) [Field k] (i j : Fin 2) :
    letI := coordAlgebra k i
    letI := coordAlgebra k j
    (pairChartIso k i j).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
        (A := coordAway k i) (B := coordAway k j)).toRingHom) =
      pullback.snd ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
        ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) := by
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  have hb : (pullbackSpecIso k (coordAway k i) (coordAway k j)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
        (A := coordAway k i) (B := coordAway k j)).toRingHom) =
      pullback.snd _ _ := pullbackSpecIso_hom_snd k (coordAway k i) (coordAway k j)
  change (pullback.congrHom (coordCover_base k 1 i) (coordCover_base k 1 j)).hom ≫
    (pullbackSpecIso k (coordAway k i) (coordAway k j)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) 
        (A := coordAway k i) (B := coordAway k j)).toRingHom) = _
  refine (congrArg (_ ≫ ·) hb).trans ?_
  exact pullback.lift_snd _ _ _ |>.trans (by simp <;> rfl)

private theorem linePairCover_fst (k : Type u) [Field k] (i j : Fin 2) :
    (linePairCover k).f (i,j) ≫ (pullback.fst _ _ : linePair k ⟶ _) =
      pullback.fst ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
        ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) ≫ coordChart k 1 i := by
  unfold linePairCover
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  exact pullback.lift_fst _ _ _

private theorem linePairCover_snd (k : Type u) [Field k] (i j : Fin 2) :
    (linePairCover k).f (i,j) ≫ (pullback.snd _ _ : linePair k ⟶ _) =
      pullback.snd ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
        ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) ≫ coordChart k 1 j := by
  unfold linePairCover
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  exact pullback.lift_snd _ _ _

private theorem pairCoefficients_scale {R : Type u} [CommRing R]
    (x y x' y' : Fin 2 → R) (u v : Rˣ)
    (hx : ∀ r, x' r = (u : R) * x r) (hy : ∀ r, y' r = (v : R) * y r) :
    ∀ r, pairCoefficients x' y' r = (↑(u * v) : R) * pairCoefficients x y r := by
  intro r
  fin_cases r
  all_goals simp [pairCoefficients, hx, hy] <;> ring

private theorem pairCoefficients_comm {R : Type u} [CommRing R] (x y : Fin 2 → R) :
    pairCoefficients x y = pairCoefficients y x := by
  funext r
  fin_cases r
  all_goals simp [pairCoefficients] <;> ring

end

noncomputable section

private def specAwayMap {R : Type u} [CommRing R] (a : R) :
    Spec (.of (Localization.Away a)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))

private theorem spec_hom_ext_away {R : Type u} [CommRing R] {Y : Scheme.{u}} {ι : Type*}
    (a : ι → R) (ha : Ideal.span (Set.range a) = ⊤) (f g : Spec (.of R) ⟶ Y)
    (h : ∀ i, specAwayMap (a i) ≫ f = specAwayMap (a i) ≫ g) : f = g := by
  apply Scheme.hom_ext_of_forall
  intro z
  have hcov := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr ha
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcov.ge (show z ∈ (⊤ : (Spec (.of R)).Opens) from trivial))
  refine ⟨PrimeSpectrum.basicOpen (a i), hi, ?_⟩
  have he := basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) (a i)
  rw [← he, Category.assoc, Category.assoc]
  exact congrArg (fun m => (basicOpenIsoSpecAway (R := CommRingCat.of R) (a i)).hom ≫ m) (h i)

private theorem affineTuple_natural (k : Type u) [Field k] {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (d : ℕ) (x : Fin (d + 1) → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range (f ∘ x)) = ⊤) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineTuple k d x hx =
      affineTuple k d (f ∘ x) hy := by
  apply spec_hom_ext_away (f ∘ x) hy
  intro i
  let A := Localization.Away (f (x i))
  let a : S →ₐ[k] A := IsScalarTower.toAlgHom k S A
  let b : R →ₐ[k] A := a.comp f
  have hunit : IsUnit (a (f (x i))) := IsLocalization.Away.algebraMap_isUnit (f (x i))
  have hspan := affineTuple_span_of_unit (x := b ∘ x) (i := i) hunit
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ _
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫ affineTuple k d x hx = _
  rw [affineTuple_natural_of_unit k b d x hx hspan i hunit,
    affineTuple_natural_of_unit k a d (f ∘ x) hy hspan i hunit]
  rfl

private theorem affineTuple_scale_global (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x y : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (u : Rˣ) (h : ∀ j, y j = (u : R) * x j) :
    affineTuple k d x hx = affineTuple k d y hy := by
  apply spec_hom_ext_away x hx
  intro i
  let A := Localization.Away (x i)
  let a : R →ₐ[k] A := IsScalarTower.toAlgHom k R A
  have hi : IsUnit (a (x i)) := IsLocalization.Away.algebraMap_isUnit (x i)
  have hj : IsUnit (a (y i)) := by
    rw [h i, map_mul]
    exact (u.isUnit.map a).mul hi
  have hx' := affineTuple_span_of_unit (x := a ∘ x) (i := i) hi
  have hy' := affineTuple_span_of_unit (x := a ∘ y) (i := i) hj
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ _
  rw [affineTuple_natural_of_unit k a d x hx hx' i hi,
    affineTuple_natural_of_unit k a d y hy hy' i hj]
  exact affineTuple_scale k d _ _ hx' hy' (Units.map a.toMonoidHom u)
    (fun j => by change a (y j) = _; rw [h j, map_mul]; rfl) i hi

end

noncomputable section

private def pairChartMap (k : Type u) [Field k] (i j : Fin 2) :
    (linePairCover k).X (i, j) ⟶ (projectiveSpace k 2).left :=
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  let x := fun r => Algebra.TensorProduct.includeLeft (R := k) (S := k)
    (B := coordAway k j) (normalizedCoord k i r)
  let y := fun r => Algebra.TensorProduct.includeRight (R := k)
    (A := coordAway k i) (normalizedCoord k j r)
  (pairChartIso k i j).hom ≫ affineTuple k 2 (pairCoefficients x y)
    (pairCoefficients_span x y i j (by simp only [x, normalizedCoord, coordRatio_self, map_one])
      (by simp only [y, normalizedCoord, coordRatio_self, map_one]))

private theorem pairCoefficients_map {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : Fin 2 → R) :
    f ∘ pairCoefficients x y = pairCoefficients (f ∘ x) (f ∘ y) := by
  funext r
  fin_cases r <;> simp [pairCoefficients, Function.comp_def]

private theorem pairChartIso_over (k : Type u) [Field k] (i j : Fin 2) :
    letI := coordAlgebra k i
    letI := coordAlgebra k j
    (pairChartIso k i j).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (coordAway k i ⊗[k] coordAway k j))) =
      (linePairCover k).f (i,j) ≫ (linePairOver k).hom := by
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  let l := Algebra.TensorProduct.includeLeft (R := k) (S := k)
    (A := coordAway k i) (B := coordAway k j)
  have hl : CommRingCat.ofHom (algebraMap k (coordAway k i)) ≫ CommRingCat.ofHom l.toRingHom =
      CommRingCat.ofHom (algebraMap k (coordAway k i ⊗[k] coordAway k j)) :=
    CommRingCat.hom_ext l.comp_algebraMap
  rw [← hl, Spec.map_comp, ← Category.assoc, linePairCoverIso_hom_left]
  change _ = (linePairCover k).f (i,j) ≫
    (pullback.fst _ _ : linePair k ⟶ _) ≫ (projectiveSpace k 1).hom
  calc
    _ = pullback.fst ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
        ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) ≫
        coordChart k 1 i ≫ (projectiveSpace k 1).hom :=
      congrArg (_ ≫ ·) (coordCover_base k 1 i).symm
    _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (projectiveSpace k 1).hom) (linePairCover_fst k i j).symm).trans
          (Category.assoc _ _ _))

private theorem pairChartMap_over (k : Type u) [Field k] (i j : Fin 2) :
    pairChartMap k i j ≫ (projectiveSpace k 2).hom =
      (linePairCover k).f (i,j) ≫ (linePairOver k).hom := by
  change (_ ≫ affineTuple k 2 _ _) ≫ (projectiveSpace k 2).hom = _
  rw [Category.assoc, affineTuple_over]
  exact pairChartIso_over k i j

private structure PairChartPresentation (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (i j : Fin 2) (m : Spec (.of R) ⟶ (linePairCover k).X (i,j)) where
  f : coordAway k i →+* R
  g : coordAway k j →+* R
  hf : ∀ c, f (algebraMap (polyGrading k (Fin 2) 0) _ (projConstants k _ c)) = algebraMap k R c
  hg : ∀ c, g (algebraMap (polyGrading k (Fin 2) 0) _ (projConstants k _ c)) = algebraMap k R c
  left_eq : m ≫ (linePairCover k).f (i,j) ≫ (pullback.fst _ _ : linePair k ⟶ _) =
    Spec.map (CommRingCat.ofHom f) ≫ coordChart k 1 i
  right_eq : m ≫ (linePairCover k).f (i,j) ≫ (pullback.snd _ _ : linePair k ⟶ _) =
    Spec.map (CommRingCat.ofHom g) ≫ coordChart k 1 j
  map_eq : m ≫ pairChartMap k i j =
    affineTuple k 2 (pairCoefficients (chartTuple k 1 i f) (chartTuple k 1 j g))
      (pairCoefficients_span _ _ i j (chartTuple_one k 1 i f) (chartTuple_one k 1 j g))

private def pairChartPresentation (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (i j : Fin 2) (m : Spec (.of R) ⟶ (linePairCover k).X (i,j))
    (hm : m ≫ (linePairCover k).f (i,j) ≫ (linePairOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    PairChartPresentation k i j m := by
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  let A := coordAway k i ⊗[k] coordAway k j
  let l := Algebra.TensorProduct.includeLeft (R := k) (S := k)
    (A := coordAway k i) (B := coordAway k j)
  let r := Algebra.TensorProduct.includeRight (R := k)
    (A := coordAway k i) (B := coordAway k j)
  have hA : (m ≫ (pairChartIso k i j).hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    rwa [Category.assoc, pairChartIso_over]
  let s := specAlgHom k (m ≫ (pairChartIso k i j).hom) hA
  have hs : Spec.map (CommRingCat.ofHom s.toRingHom) = m ≫ (pairChartIso k i j).hom :=
    specRingHom_specMap _
  let f := s.comp l
  let g := s.comp r
  refine ⟨f.toRingHom, g.toRingHom, f.commutes, g.commutes, ?_, ?_, ?_⟩
  · rw [linePairCover_fst]
    change _ = Spec.map (CommRingCat.ofHom l.toRingHom ≫ CommRingCat.ofHom s.toRingHom) ≫ _
    rw [Spec.map_comp, hs]
    calc
      _ = m ≫ ((pairChartIso k i j).hom ≫ Spec.map (CommRingCat.ofHom l.toRingHom)) ≫
          coordChart k 1 i :=
        congrArg (fun t => m ≫ t ≫ coordChart k 1 i) (linePairCoverIso_hom_left k i j).symm
      _ = _ := by simp only [Category.assoc]
  · rw [linePairCover_snd]
    change _ = Spec.map (CommRingCat.ofHom r.toRingHom ≫ CommRingCat.ofHom s.toRingHom) ≫ _
    rw [Spec.map_comp, hs]
    calc
      _ = m ≫ ((pairChartIso k i j).hom ≫ Spec.map (CommRingCat.ofHom r.toRingHom)) ≫
          coordChart k 1 j :=
        congrArg (fun t => m ≫ t ≫ coordChart k 1 j) (linePairCoverIso_hom_right k i j).symm
      _ = _ := by simp only [Category.assoc]
  · let x := fun a => l (normalizedCoord k i a)
    let y := fun a => r (normalizedCoord k j a)
    let b := pairCoefficients x y
    have hb : s ∘ b = pairCoefficients (chartTuple k 1 i f.toRingHom)
        (chartTuple k 1 j g.toRingHom) := pairCoefficients_map s.toRingHom x y
    have hu : Ideal.span (Set.range (s ∘ b)) = ⊤ := by
      rw [hb]
      exact pairCoefficients_span _ _ i j (chartTuple_one k 1 i f.toRingHom)
        (chartTuple_one k 1 j g.toRingHom)
    change m ≫ (pairChartIso k i j).hom ≫ affineTuple k 2 b _ = _
    rw [← Category.assoc, ← hs]
    exact (affineTuple_natural k s 2 b _ hu).trans (by congr 1)

private theorem pairChartMap_compare (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (i j i' j' : Fin 2) (m : Spec (.of R) ⟶ (linePairCover k).X (i,j))
    (n : Spec (.of R) ⟶ (linePairCover k).X (i',j'))
    (P : PairChartPresentation k i j m) (Q : PairChartPresentation k i' j' n)
    (h₁ : Spec.map (CommRingCat.ofHom P.f) ≫ coordChart k 1 i =
      Spec.map (CommRingCat.ofHom Q.f) ≫ coordChart k 1 i')
    (h₂ : Spec.map (CommRingCat.ofHom P.g) ≫ coordChart k 1 j =
      Spec.map (CommRingCat.ofHom Q.g) ≫ coordChart k 1 j') :
    m ≫ pairChartMap k i j = n ≫ pairChartMap k i' j' := by
  obtain ⟨u, hu⟩ := chartTuple_proportional k 1 i i' P.f Q.f P.hf Q.hf h₁
  obtain ⟨v, hv⟩ := chartTuple_proportional k 1 j j' P.g Q.g P.hg Q.hg h₂
  rw [P.map_eq, Q.map_eq]
  exact affineTuple_scale_global k 2 _ _ _ _ (u * v) (pairCoefficients_scale _ _ _ _ u v hu hv)

private theorem pairChartMap_compatible (k : Type u) [Field k] (a b : (linePairCover k).I₀) :
    pullback.fst ((linePairCover k).f a) ((linePairCover k).f b) ≫ pairChartMap k a.1 a.2 =
    pullback.snd ((linePairCover k).f a) ((linePairCover k).f b) ≫ pairChartMap k b.1 b.2 := by
  let U := linePairCover k
  let W := pullback (U.f a) (U.f b)
  let p : W ⟶ U.X a := pullback.fst _ _
  let q : W ⟶ U.X b := pullback.snd _ _
  have h : p ≫ U.f a = q ≫ U.f b := pullback.condition
  apply W.affineOpenCover.openCover.hom_ext
  intro o
  let R : Type u := W.affineOpenCover.X o
  letI : CommRing R := inferInstanceAs (CommRing (W.affineOpenCover.X o))
  let t : Spec (.of R) ⟶ W := W.affineOpenCover.f o
  change t ≫ p ≫ pairChartMap k a.1 a.2 = t ≫ q ≫ pairChartMap k b.1 b.2
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  let F : Spec (.of R) ⟶ Spec (.of k) := (t ≫ p) ≫ U.f a ≫ (linePairOver k).hom
  letI : Algebra k R := (specRingHom F).toAlgebra
  have hF : F = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
    (specRingHom_specMap F).symm
  let P := pairChartPresentation k (R := R) a.1 a.2 (t ≫ p) hF
  have hQ : (t ≫ q) ≫ U.f b ≫ (linePairOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (t ≫ · ≫ (linePairOver k).hom) h.symm).trans
        ((Category.assoc _ _ _).symm.trans hF))
  let Q := pairChartPresentation k (R := R) b.1 b.2 (t ≫ q) hQ
  apply pairChartMap_compare k (R := R) a.1 a.2 b.1 b.2 (t ≫ p) (t ≫ q) P Q
  · rw [← P.left_eq, ← Q.left_eq]
    let v : linePair k ⟶ (projectiveSpace k 1).left := pullback.fst _ _
    change (t ≫ p) ≫ U.f a ≫ v = (t ≫ q) ≫ U.f b ≫ v
    simpa only [Category.assoc] using congrArg (fun e => t ≫ e ≫ v) h
  · rw [← P.right_eq, ← Q.right_eq]
    let v : linePair k ⟶ (projectiveSpace k 1).left := pullback.snd _ _
    change (t ≫ p) ≫ U.f a ≫ v = (t ≫ q) ≫ U.f b ≫ v
    simpa only [Category.assoc] using congrArg (fun e => t ≫ e ≫ v) h

private def linePairQuotient (k : Type u) [Field k] : linePair k ⟶ (projectiveSpace k 2).left :=
  (linePairCover k).glueMorphisms (fun a => pairChartMap k a.1 a.2) (pairChartMap_compatible k)

private theorem linePairQuotient_chart (k : Type u) [Field k] (i j : Fin 2) :
    (linePairCover k).f (i,j) ≫ linePairQuotient k = pairChartMap k i j :=
  (linePairCover k).ι_glueMorphisms _ _ (i,j)

private theorem linePairQuotient_over (k : Type u) [Field k] :
    linePairQuotient k ≫ (projectiveSpace k 2).hom = (linePairOver k).hom := by
  apply (linePairCover k).hom_ext
  rintro ⟨i, j⟩
  rw [← Category.assoc, linePairQuotient_chart k i j, pairChartMap_over k i j]

end

section

open scoped Pointwise

private theorem tuple_of_chart (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    (i : Fin (d + 1)) (f : coordAway k i →+* R)
    (h : affineTuple k d x hx = Spec.map (CommRingCat.ofHom f) ≫ coordChart k d i) :
    ∃ u : Rˣ, ∀ j, x j = (u : R) * chartTuple k d i f j := by
  have hi := affineTuple_unit_of_factors k d x hx i _ h
  have hv : x i * ↑hi.unit⁻¹ = 1 :=
    (congrArg (fun r : R => r * ↑hi.unit⁻¹) hi.unit_spec.symm).trans (Units.mul_inv _)
  let hi' := isUnit_iff_exists_inv.mpr ⟨_, hv⟩
  have he' := (affineTuple_chart k d x hx i hi').symm.trans h
  letI : IsOpenImmersion (coordChart k d i) := (coordCover k d).map_prop i
  have he : tupleChartHom k d x i hi' = f :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (coordChart k d i)).mp he'))
  refine ⟨hi.unit, fun j => ?_⟩
  have hr := DFunLike.congr_fun he (coordRatio k i j)
  rw [tupleChartHom_ratio k d x i j _ hv] at hr
  change x j * ↑hi.unit⁻¹ = chartTuple k d i f j at hr
  rw [← hr, mul_left_comm, Units.mul_inv, mul_one]

private theorem pairTupleCover_span {R : Type u} [CommRing R] (x y : Fin 2 → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤) :
    Ideal.span (Set.range fun a : Fin 2 × Fin 2 => x a.1 * y a.2) = ⊤ := by
  have h : Set.range (fun a : Fin 2 × Fin 2 => x a.1 * y a.2) = Set.range x * Set.range y := by
    ext r
    constructor
    · rintro ⟨⟨i,j⟩, rfl⟩
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
    · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
      exact ⟨(i,j), rfl⟩
  rw [h, ← Ideal.span_mul_span, hx, hy, Ideal.top_mul]

private theorem pairCoefficients_span_general {R : Type u} [CommRing R] (x y : Fin 2 → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤) :
    Ideal.span (Set.range (pairCoefficients x y)) = ⊤ := by
  let I := Ideal.span (Set.range (pairCoefficients x y))
  have h₀ : x 0 * y 0 ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have h₁ : x 0 * y 1 + x 1 * y 0 ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have h₂ : x 1 * y 1 ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have hs (a : Fin 2 × Fin 2) : x a.1 * y a.2 ∈ I.radical := by
    rcases a with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact Ideal.le_radical h₀
    · refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
      change (x 0 * y 1) ^ 2 ∈ I
      have hh : (x 0 * y 1) ^ 2 = (x 0 * y 1) * (x 0 * y 1 + x 1 * y 0) -
          (x 0 * y 0) * (x 1 * y 1) := by ring
      rw [hh]
      exact I.sub_mem (I.mul_mem_left _ h₁) (I.mul_mem_left _ h₂)
    · refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
      change (x 1 * y 0) ^ 2 ∈ I
      have hh : (x 1 * y 0) ^ 2 = (x 1 * y 0) * (x 0 * y 1 + x 1 * y 0) -
          (x 0 * y 0) * (x 1 * y 1) := by ring
      rw [hh]
      exact I.sub_mem (I.mul_mem_left _ h₁) (I.mul_mem_left _ h₂)
    · exact Ideal.le_radical h₂
  have hh : Ideal.span (Set.range fun a : Fin 2 × Fin 2 => x a.1 * y a.2) ≤ I.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hs a)
  rw [pairTupleCover_span x y hx hy] at hh
  exact Ideal.radical_eq_top.mp (top_unique hh)

private def tuplePair (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) : Spec (.of R) ⟶ linePair k :=
  pullback.lift (affineTuple k 1 x hx) (affineTuple k 1 y hy)
    ((affineTuple_over k 1 x hx).trans (affineTuple_over k 1 y hy).symm)

private theorem tuplePair_over (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) :
    tuplePair k x y hx hy ≫ (linePairOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  change tuplePair k x y hx hy ≫ pullback.fst _ _ ≫ (projectiveSpace k 1).hom = _
  calc
    _ = (tuplePair k x y hx hy ≫ pullback.fst _ _) ≫ (projectiveSpace k 1).hom :=
      (Category.assoc _ _ _).symm
    _ = affineTuple k 1 x hx ≫ (projectiveSpace k 1).hom :=
      congrArg (· ≫ (projectiveSpace k 1).hom) (pullback.lift_fst _ _ _)
    _ = _ := affineTuple_over k 1 x hx

private theorem tuplePair_chart_lift (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (i j : Fin 2) (hi : IsUnit (x i)) (hj : IsUnit (y j)) :
    ∃ (p : Spec (.of R) ⟶ (linePairCover k).X (i,j)),
      p ≫ (linePairCover k).f (i,j) = tuplePair k x y hx hy := by
  let l := Spec.map (CommRingCat.ofHom (tupleChartHom k 1 x i hi))
  let r := Spec.map (CommRingCat.ofHom (tupleChartHom k 1 y j hj))
  have hl : affineTuple k 1 x hx = l ≫ coordChart k 1 i := affineTuple_chart k 1 x hx i hi
  have hr : affineTuple k 1 y hy = r ≫ coordChart k 1 j := affineTuple_chart k 1 y hy j hj
  have h : l ≫ coordChart k 1 i ≫ (projectiveSpace k 1).hom =
      r ≫ coordChart k 1 j ≫ (projectiveSpace k 1).hom := by
    rw [← Category.assoc, ← Category.assoc, ← hl, ← hr, affineTuple_over, affineTuple_over]
  let m := pullback.lift l r h
  have hl' : (m : Spec (.of R) ⟶ (linePairCover k).X (i,j)) ≫ _ = l := pullback.lift_fst _ _ _
  have hr' : (m : Spec (.of R) ⟶ (linePairCover k).X (i,j)) ≫ _ = r := pullback.lift_snd _ _ _
  refine ⟨m, pullback.hom_ext ?_ ?_⟩
  · let pr : linePair k ⟶ (projectiveSpace k 1).left := pullback.fst _ _
    calc
      _ = m ≫ ((linePairCover k).f (i,j) ≫ pr) := Category.assoc _ _ _
      _ = m ≫ pullback.fst ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
          ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) ≫ coordChart k 1 i :=
        congrArg (m ≫ ·) (linePairCover_fst k i j)
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coordChart k 1 i) hl').trans
          (hl.symm.trans (pullback.lift_fst _ _ _).symm))
  · let pr : linePair k ⟶ (projectiveSpace k 1).left := pullback.snd _ _
    calc
      _ = m ≫ ((linePairCover k).f (i,j) ≫ pr) := Category.assoc _ _ _
      _ = m ≫ pullback.snd ((coordCover k 1).f i ≫ (projectiveSpace k 1).hom)
          ((coordCover k 1).f j ≫ (projectiveSpace k 1).hom) ≫ coordChart k 1 j :=
        congrArg (m ≫ ·) (linePairCover_snd k i j)
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coordChart k 1 j) hr').trans
          (hr.symm.trans (pullback.lift_snd _ _ _).symm))

private theorem linePairQuotient_eval_units (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤)
    (hxy : Ideal.span (Set.range (pairCoefficients x y)) = ⊤)
    (i j : Fin 2) (hi : IsUnit (x i)) (hj : IsUnit (y j)) :
    tuplePair k x y hx hy ≫ linePairQuotient k = affineTuple k 2 (pairCoefficients x y) hxy := by
  obtain ⟨m, hm⟩ := tuplePair_chart_lift k x y hx hy i j hi hj
  have hbase : m ≫ (linePairCover k).f (i,j) ≫ (linePairOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (linePairOver k).hom) hm).trans (tuplePair_over k x y hx hy))
  let P := pairChartPresentation k i j m hbase
  have hl : affineTuple k 1 x hx = Spec.map (CommRingCat.ofHom P.f) ≫ coordChart k 1 i := by
    let pr : linePair k ⟶ (projectiveSpace k 1).left := pullback.fst _ _
    exact (pullback.lift_fst _ _ _).symm.trans
      ((congrArg (· ≫ pr) hm.symm).trans
        ((Category.assoc _ _ _).trans P.left_eq))
  have hr : affineTuple k 1 y hy = Spec.map (CommRingCat.ofHom P.g) ≫ coordChart k 1 j := by
    let pr : linePair k ⟶ (projectiveSpace k 1).left := pullback.snd _ _
    exact (pullback.lift_snd _ _ _).symm.trans
      ((congrArg (· ≫ pr) hm.symm).trans
        ((Category.assoc _ _ _).trans P.right_eq))
  obtain ⟨u, hu⟩ := tuple_of_chart k 1 x hx i P.f hl
  obtain ⟨v, hv⟩ := tuple_of_chart k 1 y hy j P.g hr
  rw [← hm, Category.assoc, linePairQuotient_chart k i j, P.map_eq]
  exact affineTuple_scale_global k 2 _ _ _ _ (u * v) (pairCoefficients_scale _ _ _ _ u v hu hv)

end

section

open scoped Pointwise

private def linePairSwap (k : Type u) [Field k] : linePair k ⟶ linePair k :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

private theorem linePairSwap_tuple (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) :
    tuplePair k x y hx hy ≫ linePairSwap k = tuplePair k y x hy hx := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (tuplePair k x y hx hy ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (tuplePair k x y hx hy ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm))

private theorem affineTuple_congr (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) {x y : Fin (d + 1) → R} (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (h : x = y) :
    affineTuple k d x hx = affineTuple k d y hy := by
  subst y
  rfl

private theorem linePairQuotient_swap_on_tuples (k : Type u) [Field k] {R : Type u} [CommRing R]
    [Algebra k R] (x y : Fin 2 → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (i j : Fin 2) (hi : IsUnit (x i)) (hj : IsUnit (y j)) :
    tuplePair k x y hx hy ≫ linePairSwap k ≫ linePairQuotient k =
      tuplePair k x y hx hy ≫ linePairQuotient k := by
  rw [← Category.assoc, linePairSwap_tuple]
  let hxy := pairCoefficients_span_general x y hx hy
  let hyx := pairCoefficients_span_general y x hy hx
  rw [linePairQuotient_eval_units k y x hy hx hyx j i hj hi,
    linePairQuotient_eval_units k x y hx hy hxy i j hi hj]
  exact affineTuple_congr k 2 hyx hxy (pairCoefficients_comm y x)

private theorem linePairQuotient_swap_on_chart (k : Type u) [Field k] {R : Type u} [CommRing R]
    [Algebra k R] (i j : Fin 2) (m : Spec (.of R) ⟶ (linePairCover k).X (i,j))
    (hm : m ≫ (linePairCover k).f (i,j) ≫ (linePairOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    (m ≫ (linePairCover k).f (i,j)) ≫ linePairSwap k ≫ linePairQuotient k =
      (m ≫ (linePairCover k).f (i,j)) ≫ linePairQuotient k := by
  let P := pairChartPresentation k i j m hm
  let x := chartTuple k 1 i P.f
  let y := chartTuple k 1 j P.g
  have hi : IsUnit (x i) := by
    change IsUnit (chartTuple k 1 i P.f i)
    rw [chartTuple_one]
    exact isUnit_one
  have hj : IsUnit (y j) := by
    change IsUnit (chartTuple k 1 j P.g j)
    rw [chartTuple_one]
    exact isUnit_one
  have hx := affineTuple_span_of_unit hi
  have hy := affineTuple_span_of_unit hj
  have hl : m ≫ (linePairCover k).f (i,j) = tuplePair k x y hx hy := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (P.left_eq.trans
        ((chartTuple_map k 1 i P.f P.hf).symm.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans (P.right_eq.trans
        ((chartTuple_map k 1 j P.g P.hg).symm.trans (pullback.lift_snd _ _ _).symm))
  rw [hl]
  exact linePairQuotient_swap_on_tuples k x y hx hy i j hi hj

private theorem linePairQuotient_swap_chart_affine (k : Type u) [Field k] (i j : Fin 2) :
    (linePairCover k).f (i,j) ≫ linePairSwap k ≫ linePairQuotient k =
      (linePairCover k).f (i,j) ≫ linePairQuotient k := by
  letI := coordAlgebra k i
  letI := coordAlgebra k j
  let e := pairChartIso k i j
  let f := (linePairCover k).f (i,j)
  let p := (linePairOver k).hom
  have he := pairChartIso_over k i j
  let R := coordAway k i ⊗[k] coordAway k j
  let a : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have h : e.inv ≫ f ≫ p = a :=
    (congrArg (e.inv ≫ ·) he.symm).trans (e.inv_hom_id_assoc a)
  apply (cancel_epi e.inv).mp
  exact (Category.assoc _ _ _).symm.trans
    ((linePairQuotient_swap_on_chart k i j e.inv h).trans (Category.assoc _ _ _))

private theorem linePairQuotient_swap (k : Type u) [Field k] :
    linePairSwap k ≫ linePairQuotient k = linePairQuotient k := by
  apply (linePairCover k).hom_ext
  rintro ⟨i,j⟩
  exact linePairQuotient_swap_chart_affine k i j

private def projectiveLineSquare (k : Type u) [Field k] :
    cartesianPower (projectiveSpace k 1) 2 ⟶ projectiveSpace k 2 :=
  (powerTwoIsoLinePair k).hom ≫ Over.homMk (linePairQuotient k) (linePairQuotient_over k)

private theorem projectiveLineSquare_invariant (k : Type u) [Field k] (σ : Equiv.Perm (Fin 2)) :
    permute (projectiveSpace k 1) σ ≫ projectiveLineSquare k = projectiveLineSquare k := by
  let C := projectiveSpace k 1
  let π (i : Fin 2) := Pi.π (fun _ : Fin 2 => C) i
  let e := powerTwoIsoLinePair k
  have hp (i : Fin 2) : permute C σ ≫ π i = π (σ i) := Pi.lift_π _ _
  have h₀ : e.hom.left ≫ (pullback.fst _ _ : linePair k ⟶ _) = (π 0).left :=
    pullback.lift_fst _ _ _
  have h₁ : e.hom.left ≫ (pullback.snd _ _ : linePair k ⟶ _) = (π 1).left :=
    pullback.lift_snd _ _ _
  have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases (σ 0) with h0 | h0 <;> rcases hcases (σ 1) with h1 | h1
  · exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h0.trans h1.symm)) |>.elim
  · have h : permute C σ = 𝟙 _ := by
      apply Pi.hom_ext
      intro i
      rw [Category.id_comp]
      fin_cases i
      · exact (hp 0).trans (congrArg π h0)
      · exact (hp 1).trans (congrArg π h1)
    rw [h, Category.id_comp]
  · let E : (cartesianPower C 2).left ⟶ linePair k := e.hom.left
    let P := (permute C σ).left
    have h : P ≫ E = E ≫ linePairSwap k := by
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) h₀).trans
          ((congrArg Over.Hom.left ((hp 0).trans (congrArg π h0))).trans
            (h₁.symm.trans ((congrArg (E ≫ ·) (pullback.lift_fst _ _ _).symm).trans
              (Category.assoc _ _ _).symm))))
      · exact (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) h₁).trans
          ((congrArg Over.Hom.left ((hp 1).trans (congrArg π h1))).trans
            (h₀.symm.trans ((congrArg (E ≫ ·) (pullback.lift_snd _ _ _).symm).trans
              (Category.assoc _ _ _).symm))))
    apply Over.OverMorphism.ext
    change P ≫ E ≫ linePairQuotient k = E ≫ linePairQuotient k
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ linePairQuotient k) h).trans
      ((Category.assoc _ _ _).trans (congrArg (E ≫ ·) (linePairQuotient_swap k))))
  · exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h0.trans h1.symm)) |>.elim

end

section

open scoped Pointwise

private def appendZeroOnLine (k : Type u) [Field k] : (projectiveSpace k 1).left ⟶ linePair k :=
  pullback.lift (𝟙 _) ((projectiveSpace k 1).hom ≫ (projectiveLine_zero k).left)
    ((Category.id_comp _).trans
      (((Category.assoc _ _ _).trans
        ((congrArg ((projectiveSpace k 1).hom ≫ ·) (Over.w (projectiveLine_zero k))).trans
          (Category.comp_id _))).symm))

private theorem appendPoint_zero_under_pair (k : Type u) [Field k] :
    (appendPoint (projectiveLine_zero k) 1).left ≫ (powerTwoIsoLinePair k).hom.left =
      (symmetricPowerOne (projectiveSpace k 1)).quotient.left ≫ appendZeroOnLine k := by
  let C := projectiveSpace k 1
  let π (i : Fin 2) := Pi.π (fun _ : Fin 2 => C) i
  let a := appendPoint (projectiveLine_zero k) 1
  let q := (symmetricPowerOne C).quotient
  let E : (cartesianPower C 2).left ⟶ linePair k := (powerTwoIsoLinePair k).hom.left
  change a.left ≫ E = q.left ≫ appendZeroOnLine k
  have h₀ : E ≫ (pullback.fst _ _ : linePair k ⟶ _) = (π 0).left :=
    pullback.lift_fst _ _ _
  have h₁ : E ≫ (pullback.snd _ _ : linePair k ⟶ _) = (π 1).left :=
    pullback.lift_snd _ _ _
  have h₀' : a ≫ π 0 = q := Pi.lift_π _ _
  have h₁' : a ≫ π 1 = Over.homMk (cartesianPower C 1).hom ≫ projectiveLine_zero k :=
    Pi.lift_π _ _
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (a.left ≫ ·) h₀).trans ((congrArg Over.Hom.left h₀').trans
        ((Category.comp_id q.left).symm.trans
          ((congrArg (q.left ≫ ·) (pullback.lift_fst _ _ _).symm).trans
            (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (a.left ≫ ·) h₁).trans ((congrArg Over.Hom.left h₁').trans
        ((congrArg (· ≫ (projectiveLine_zero k).left) (Over.w q).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (q.left ≫ ·) (pullback.lift_snd _ _ _).symm).trans
              (Category.assoc _ _ _).symm)))))

end

set_option maxHeartbeats 1200000 in
private theorem affineTuple_away (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d : ℕ) (x : Fin (d + 1) → R) (hx : Ideal.span (Set.range x) = ⊤)
    (t : MvPolynomial (Fin (d + 1)) k) (ht : t ∈ polyGrading k (Fin (d + 1)) 1)
    (hi : IsUnit (tupleEval k d x t)) :
    affineTuple k d x hx =
      Spec.map (CommRingCat.ofHom ((Localization.awayLift (tupleEval k d x) t hi).comp
        (algebraMap (Away (polyGrading k (Fin (d + 1))) t) _))) ≫
      Proj.awayι _ t ht Nat.zero_lt_one := by
  let X := Spec (.of R)
  let f := ((Scheme.ΓSpecIso (.of R)).inv).hom.comp (tupleEval k d x)
  let V := X.basicOpen (f t)
  let U := Proj.basicOpen (polyGrading k (Fin (d+1))) t
  let m := affineTuple k d x hx
  have hpre : m ⁻¹ᵁ U = V :=
    Proj.fromOfGlobalSections_preimage_basicOpen _ f _ Nat.zero_lt_one ht
  have hV : V = ⊤ := by
    change X.basicOpen (f t) = ⊤
    rw [show f t = (Scheme.ΓSpecIso (.of R)).inv (tupleEval k d x t) by rfl]
    rw [basicOpen_eq_of_affine (R := .of R)]
    apply top_unique
    intro z _
    change tupleEval k d x t ∉ z.asIdeal
    intro hz
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hi)
  have hf : V.ι ≫ m = Proj.toBasicOpenOfGlobalSections (polyGrading k (Fin (d+1))) f rfl
      Nat.zero_lt_one ht ≫ U.ι := by
    rw [← Scheme.Hom.resLE_comp_ι m hpre.ge]
    congr 1
    exact Proj.fromOfGlobalSections_resLE _ f _ Nat.zero_lt_one ht
  have hIso : IsIso V.ι := by
    rw [hV, ← Scheme.topIso_hom]
    infer_instance
  let ΓR := (Scheme.ΓSpecIso (.of R)).hom
  have hunit : IsUnit (ΓR (f t)) := by
    have he : ΓR (f t) = tupleEval k d x t := by simp [ΓR, f]
    rwa [he]
  let L := Localization.Away (f t)
  let b := Localization.awayLift ΓR.hom (f t) hunit
  let e : (Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen (f t)
  let a : V.toScheme ⟶ Spec (.of L) :=
    (X.isoOfEq (X.toSpecΓ_preimage_basicOpen (f t))).inv ≫ X.toSpecΓ ∣_ e ≫
      (basicOpenIsoSpecAway (f t)).hom
  have ha : V.ι ≫ Spec.map (CommRingCat.ofHom b) = a := by
    apply (cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)))).mp
    rw [Category.assoc, ← Spec.map_comp]
    have hb : b.comp (algebraMap Γ(X, ⊤) L) = ΓR.hom :=
      IsLocalization.Away.lift_comp _ _
    rw [show CommRingCat.ofHom (algebraMap Γ(X, ⊤) L) ≫ CommRingCat.ofHom b = ΓR
      from CommRingCat.hom_ext hb]
    rw [show Spec.map ΓR = X.toSpecΓ from SpecMap_ΓSpecIso_hom _]
    have hloc : (basicOpenIsoSpecAway (R := Γ(X, ⊤)) (f t)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)) = e.ι :=
      basicOpenIsoSpecAway_hom_SpecMap (f t)
    simp only [a, Category.assoc, hloc, morphismRestrict_ι]
    simpa only [Category.assoc] using congrArg
      (fun q : V.toScheme ⟶ X => q ≫ X.toSpecΓ)
      (Scheme.isoOfEq_inv_ι X (X.toSpecΓ_preimage_basicOpen (f t))).symm
  let g : Localization.Away t →+* L := IsLocalization.map (M := Submonoid.powers t)
    (T := Submonoid.powers (f t)) L f (by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  let h := Localization.awayLift (tupleEval k d x) t (hi)
  have he : b.comp g = h := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    rw [RingHom.comp_assoc, IsLocalization.map_comp, ← RingHom.comp_assoc,
      IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, f, ΓR]
    exact congrArg (fun w : CommRingCat.of R ⟶ CommRingCat.of R => w (tupleEval k d x z))
      (Scheme.ΓSpecIso (.of R)).inv_hom_id
  apply (cancel_epi V.ι).1
  change V.ι ≫ m = _
  rw [hf]
  change (a ≫ Spec.map (CommRingCat.ofHom (g.comp (algebraMap _ _))) ≫
    (Proj.basicOpenIsoSpec _ t ht Nat.zero_lt_one).inv) ≫ U.ι = _
  have hU : (Proj.basicOpenIsoSpec _ t ht Nat.zero_lt_one).inv ≫ U.ι =
      Proj.awayι _ t ht Nat.zero_lt_one :=
    Proj.basicOpenIsoSpec_inv_ι _ _ _ _
  rw [Category.assoc _ _ U.ι, Category.assoc _ _ U.ι, hU]
  have hring : CommRingCat.ofHom (g.comp (algebraMap _ _)) ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom (h.comp (algebraMap (Away (polyGrading k (Fin (d + 1))) t) (Localization.Away t))) :=
    CommRingCat.hom_ext (show b.comp (g.comp (algebraMap _ _)) = h.comp (algebraMap _ _) by
      rw [← RingHom.comp_assoc, he])
  rw [← ha]
  simp only [Category.assoc, ← Spec.map_comp_assoc]
  change V.ι ≫ Spec.map (CommRingCat.ofHom (g.comp (algebraMap (Away (polyGrading k (Fin (d + 1))) t) _)) ≫
    CommRingCat.ofHom b) ≫ _ = _
  rw [hring]
  rfl

private theorem affineTuple_map_graded (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d e : ℕ) (x : Fin (d + 1) → R) (y : Fin (e + 1) → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (p : polyGrading k (Fin (e + 1)) →+*ᵍ polyGrading k (Fin (d + 1)))
    (hp : (polyGrading k (Fin (d + 1)))₊ ≤ (polyGrading k (Fin (e + 1)))₊.map p)
    (he : (tupleEval k d x).comp p.toRingHom = tupleEval k e y)
    (i : Fin (e + 1)) (hi : IsUnit (y i)) :
    affineTuple k d x hx ≫ Proj.map p hp = affineTuple k e y hy := by
  let t : MvPolynomial (Fin (e + 1)) k := MvPolynomial.X i
  let t' := p t
  have ht : t ∈ polyGrading k (Fin (e + 1)) 1 := coord_mem k i
  have ht' : t' ∈ polyGrading k (Fin (d + 1)) 1 := p.2 ht
  have hin : IsUnit (tupleEval k e y t) := by simpa [t, tupleEval] using hi
  have hout : IsUnit (tupleEval k d x t') := by
    have h := DFunLike.congr_fun he t
    change tupleEval k d x t' = tupleEval k e y t at h
    rwa [h]
  let A := Localization.Away t
  let B := Localization.Away t'
  let a := Localization.awayLift (tupleEval k e y) t hin
  let b := Localization.awayLift (tupleEval k d x) t' hout
  let v : A →+* B := IsLocalization.map (M := Submonoid.powers t) (T := Submonoid.powers t') B
    p.toRingHom (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]; exact le_rfl)
  have hv : b.comp v = a := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    rw [RingHom.comp_assoc, IsLocalization.map_comp, ← RingHom.comp_assoc,
      IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
    exact he
  have hring :
      (b.comp (algebraMap (Away (polyGrading k (Fin (d + 1))) t') B)).comp
          (Away.map p t) = a.comp (algebraMap (Away (polyGrading k (Fin (e + 1))) t) A) := by
    rw [← hv, RingHom.comp_assoc, RingHom.comp_assoc]
    congr 1
    apply RingHom.ext
    intro z
    obtain ⟨n, w, hw, rfl⟩ := z.mk_surjective _ ht
    rw [RingHom.comp_apply, RingHom.comp_apply, Away.map_mk]
    change (Away.mk _ ht' n (p w) (p.2 hw)).val =
      v (Away.mk _ ht n w hw).val
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk']
    change _ = IsLocalization.map _ p.toRingHom _ (IsLocalization.mk' _ _ _)
    rw [IsLocalization.map_mk']
    congr 1
    apply Subtype.ext
    exact (map_pow p t n).symm
  have h₁ := affineTuple_away k d x hx t' ht' hout
  have h₂ := affineTuple_away k e y hy t ht hin
  change affineTuple k d x hx ≫ Proj.map p hp = affineTuple k e y hy
  refine (congrArg (fun m : Spec (.of R) ⟶ (projectiveSpace k d).left =>
    m ≫ Proj.map p hp) h₁).trans (?_ : _ = _)
  refine Eq.trans ?_ h₂.symm
  have hmap := Proj.awayι_comp_map p hp Nat.zero_lt_one t ht
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hmap).trans ?_)
  rw [← Spec.map_comp_assoc]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι _ t ht Nat.zero_lt_one) hring

private theorem projectiveLine_zero_tuple (k : Type u) [Field k] :
    (projectiveLine_zero k).left = algebraicPoint k (0 : k) := by
  change Spec.map (CommRingCat.ofHom (coordOrigin k (0 : Fin 2))) ≫ coordChart k 1 0 =
    affineTuple k 1 (![1, 0] : Fin 2 → k) _
  have hu : (![1, 0] : Fin 2 → k) 0 * 1 = 1 := by simp
  rw [affineTuple_chart k 1 _ _ 0 (isUnit_iff_exists_inv.mpr ⟨1, hu⟩)]
  congr 2
  apply CommRingCat.hom_ext
  apply coordRing_hom_ext
  · intro c
    change coordOrigin k (0 : Fin 2) _ = tupleChartHom k 1 ![1, 0] 0 (isUnit_iff_exists_inv.mpr ⟨1, hu⟩) _
    rw [tupleChartHom_const]
    exact DFunLike.congr_fun (coordOrigin_constants k (0 : Fin 2)) c
  · intro j
    change coordOrigin k (0 : Fin 2) (coordRatio k 0 j) = tupleChartHom k 1 ![1, 0] 0 (isUnit_iff_exists_inv.mpr ⟨1, hu⟩) (coordRatio k 0 j)
    rw [tupleChartHom_ratio k 1 _ 0 j 1 hu, mul_one]
    fin_cases j
    · change coordOrigin k (0 : Fin 2) (coordRatio k 0 0) = 1
      rw [coordRatio_self, map_one]
    · change coordOrigin k (0 : Fin 2) (coordRatio k 0 1) = 0
      have h : coordEquiv k (0 : Fin 2) (MvPolynomial.X ⟨1, by decide⟩) =
          coordRatio k (0 : Fin 2) 1 := by
        change coordFromPoly k (0 : Fin 2) (MvPolynomial.X _) = _
        simp [coordFromPoly]
      rw [← h]
      change MvPolynomial.eval (fun _ => 0)
        ((coordEquiv k (0 : Fin 2)).symm ((coordEquiv k (0 : Fin 2)) (MvPolynomial.X _))) = 0
      rw [RingEquiv.symm_apply_apply, MvPolynomial.eval_X]

private theorem append_zero_tuple (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤) :
    affineTuple k 1 x hx ≫ appendZeroOnLine k =
      tuplePair k x (![1, 0] : Fin 2 → R) hx (affineTuple_span_of_unit (i := 0) isUnit_one) := by
  let s := affineTuple k 1 x hx
  let z := appendZeroOnLine k
  let y : Fin 2 → R := ![1, 0]
  let hy := affineTuple_span_of_unit (i := 0) (show IsUnit (y 0) from isUnit_one)
  let L : linePair k ⟶ (projectiveSpace k 1).left := pullback.fst _ _
  let R' : linePair k ⟶ (projectiveSpace k 1).left := pullback.snd _ _
  apply pullback.hom_ext
  · change (s ≫ z) ≫ L = tuplePair k x y hx hy ≫ L
    exact (Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm))
  · change (s ≫ z) ≫ R' = tuplePair k x y hx hy ≫ R'
    have hn : s ≫ (projectiveSpace k 1).hom ≫ (projectiveLine_zero k).left =
        algebraicPoint k (0 : R) := by
      have h := algebraicPoint_natural k (0 : k) (Algebra.ofId k R)
      rw [map_zero] at h
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (projectiveLine_zero k).left) (affineTuple_over k 1 x hx)).trans
          ((congrArg (_ ≫ ·) (projectiveLine_zero_tuple k)).trans h))
    exact (Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (pullback.lift_snd _ _ _)).trans
        (hn.trans (pullback.lift_snd _ _ _).symm))

private theorem plane_tuple_drop (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (i : Fin 2) (hi : IsUnit (x i)) :
    affineTuple k 1 x hx ≫ projectiveLineInPlane k =
      affineTuple k 2 (![x 0, x 1, 0] : Fin 3 → R)
        (affineTuple_span_of_unit (i := i.castSucc) (by fin_cases i <;> exact hi)) := by
  let y : Fin 3 → R := ![x 0, x 1, 0]
  have hy : IsUnit (y i.castSucc) := by fin_cases i <;> exact hi
  change affineTuple k 1 x hx ≫ Proj.map (dropLastCoord k) (dropLastCoord_irrelevant k) =
    affineTuple k 2 y (affineTuple_span_of_unit hy)
  refine affineTuple_map_graded k 1 2 x y hx (affineTuple_span_of_unit hy)
    (dropLastCoord k) (dropLastCoord_irrelevant k) ?_ i.castSucc hy
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [tupleEval, dropLastCoord]
  · intro j
    change (MvPolynomial.aeval x) ((MvPolynomial.aeval (lastCoordValue k)) (MvPolynomial.X j)) =
      (MvPolynomial.aeval y) (MvPolynomial.X j)
    simp only [MvPolynomial.aeval_X]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · rw [show lastCoordValue k (Fin.last 2) = 0 from Fin.lastCases_last]
      rw [map_zero]
      rfl
    · rw [show lastCoordValue k l.castSucc = MvPolynomial.X l from Fin.lastCases_castSucc l,
        MvPolynomial.aeval_X]
      fin_cases l <;> rfl

private theorem append_zero_quotient (k : Type u) [Field k] :
    appendZeroOnLine k ≫ linePairQuotient k = projectiveLineInPlane k := by
  apply (coordCover k 1).openCover.hom_ext
  intro i
  change Fin 2 at i
  letI := coordAlgebra k i
  let R := coordAway k i
  let x : Fin 2 → R := chartTuple k 1 i (RingHom.id R)
  have hi : IsUnit (x i) := by
    change IsUnit (chartTuple k 1 i (RingHom.id R) i)
    rw [chartTuple_one]
    exact isUnit_one
  let hx := affineTuple_span_of_unit hi
  have he : affineTuple k 1 x hx = coordChart k 1 i := by
    rw [chartTuple_map k 1 i (RingHom.id R) (fun _ => rfl)]
    change Spec.map (𝟙 _) ≫ _ = _
    simp
  change coordChart k 1 i ≫ appendZeroOnLine k ≫ linePairQuotient k =
    coordChart k 1 i ≫ projectiveLineInPlane k
  rw [← he, ← Category.assoc, append_zero_tuple, plane_tuple_drop k x hx i hi]
  let y : Fin 2 → R := ![1, 0]
  have hy : IsUnit (y 0) := isUnit_one
  rw [linePairQuotient_eval_units k x y hx (affineTuple_span_of_unit hy)
    (pairCoefficients_span_general _ _ hx (affineTuple_span_of_unit hy)) i 0 hi hy]
  apply affineTuple_congr
  funext j
  fin_cases j <;> simp [pairCoefficients, y]

private theorem projectiveLineSquare_append (k : Type u) [Field k] :
    (symmetricPowerOne (projectiveSpace k 1)).quotient ≫ projectiveLineInPlaneOver k =
      appendPoint (projectiveLine_zero k) 1 ≫ projectiveLineSquare k := by
  apply Over.OverMorphism.ext
  change (symmetricPowerOne (projectiveSpace k 1)).quotient.left ≫ projectiveLineInPlane k =
      (appendPoint (projectiveLine_zero k) 1).left ≫
        (powerTwoIsoLinePair k).hom.left ≫ linePairQuotient k
  let q : (cartesianPower (projectiveSpace k 1) 1).left ⟶ (projectiveSpace k 1).left :=
    (symmetricPowerOne (projectiveSpace k 1)).quotient.left
  change q ≫ projectiveLineInPlane k = _
  exact (congrArg (q ≫ ·) (append_zero_quotient k).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ linePairQuotient k) (appendPoint_zero_under_pair k).symm).trans
        (Category.assoc _ _ _)))

private def linearGradedMap (k : Type u) [Field k] (d : ℕ)
    (x : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k)
    (hx : ∀ i, x i ∈ polyGrading k _ 1) :
    polyGrading k (Fin (d + 1)) →+*ᵍ polyGrading k (Fin (d + 1)) where
  __ := (MvPolynomial.aeval x).toRingHom
  map_mem := by
    intro n p hp
    change p.IsHomogeneous n at hp
    change ((MvPolynomial.aeval x) p).IsHomogeneous n
    simpa only [one_mul] using hp.aeval x hx

private theorem graded_inverse_irrelevant (k : Type u) [Field k] (d : ℕ)
    (p q : polyGrading k (Fin (d + 1)) →+*ᵍ polyGrading k (Fin (d + 1)))
    (h : p.comp q = GradedRingHom.id _) :
    (polyGrading k (Fin (d + 1)))₊ ≤ (polyGrading k (Fin (d + 1)))₊.map p := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn x hx
  have he : p (q x) = x := DFunLike.congr_fun h x
  rw [← he]
  exact Ideal.mem_map_of_mem p.toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hn (q.2 hx))

private theorem graded_map_eq_id (k : Type u) [Field k] (d : ℕ)
    (p : polyGrading k (Fin (d+1)) →+*ᵍ polyGrading k (Fin (d+1)))
    (hp : (polyGrading k (Fin (d+1)))₊ ≤ (polyGrading k (Fin (d+1)))₊.map p)
    (h : p = GradedRingHom.id _) :
    Proj.map p hp = 𝟙 (Proj (polyGrading k (Fin (d+1)))) := by
  subst p
  exact Proj.map_id

private def gradedProjectiveIso (k : Type u) [Field k] (d : ℕ)
    (p q : polyGrading k (Fin (d + 1)) →+*ᵍ polyGrading k (Fin (d + 1)))
    (h : p.comp q = GradedRingHom.id _) (h' : q.comp p = GradedRingHom.id _) :
    (projectiveSpace k d).left ≅ (projectiveSpace k d).left where
  hom := Proj.map p (graded_inverse_irrelevant k d p q h)
  inv := Proj.map q (graded_inverse_irrelevant k d q p h')
  hom_inv_id := by
    change Proj.map p _ ≫ Proj.map q _ = 𝟙 (Proj _)
    rw [← Proj.map_comp]
    exact graded_map_eq_id k d _ _ h
  inv_hom_id := by
    change Proj.map q _ ≫ Proj.map p _ = 𝟙 (Proj _)
    rw [← Proj.map_comp]
    exact graded_map_eq_id k d _ _ h'

private def standardAffineTuple (k : Type u) [Field k] (d : ℕ) :
    Fin (d + 1) → MvPolynomial (Fin d) k :=
  Fin.cases 1 MvPolynomial.X

private def standardAffineChart (k : Type u) [Field k] (d : ℕ) :
    Spec (.of (MvPolynomial (Fin d) k)) ⟶ (projectiveSpace k d).left :=
  affineTuple k d (standardAffineTuple k d) (affineTuple_span_of_unit (i := 0) isUnit_one)

private def standardAffineRingIso (k : Type u) [Field k] (d : ℕ) :
    coordAway k (0 : Fin (d + 1)) ≃+* MvPolynomial (Fin d) k :=
  (coordEquiv k (0 : Fin (d + 1))).symm.trans
    (MvPolynomial.renameEquiv k (finSuccAboveEquiv 0).symm).toRingEquiv

private theorem standardAffineChart_eq (k : Type u) [Field k] (d : ℕ) :
    standardAffineChart k d =
      Spec.map (CommRingCat.ofHom (standardAffineRingIso k d).toRingHom) ≫ coordChart k d 0 := by
  let x := standardAffineTuple k d
  have h : x 0 * 1 = 1 := one_mul _
  change affineTuple k d x _ = _
  rw [affineTuple_chart k d x _ 0 (isUnit_iff_exists_inv.mpr ⟨1, h⟩)]
  congr 2
  apply CommRingCat.hom_ext
  apply coordRing_hom_ext
  · intro c
    change tupleChartHom k d x 0 (isUnit_iff_exists_inv.mpr ⟨1, h⟩) _ = standardAffineRingIso k d _
    rw [tupleChartHom_const]
    have hC : coordEquiv k (0 : Fin (d + 1)) (MvPolynomial.C c) =
        algebraMap (polyGrading k (Fin (d + 1)) 0) _ (projConstants k _ c) := by
      change coordFromPoly k (0 : Fin (d + 1)) (MvPolynomial.C c) = _
      simp [coordFromPoly]
    rw [← hC]
    simp [standardAffineRingIso, MvPolynomial.algebraMap_eq]
  · intro i
    change tupleChartHom k d x 0 (isUnit_iff_exists_inv.mpr ⟨1, h⟩) (coordRatio k 0 i) = standardAffineRingIso k d (coordRatio k 0 i)
    rw [tupleChartHom_ratio k d x 0 i 1 h, mul_one]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [coordRatio_self, map_one]
      rfl
    · have hj : (finSuccAboveEquiv (0 : Fin (d+1)) j).1 = j.succ := by
        simp [finSuccAboveEquiv]
      have hX : coordEquiv k (0 : Fin (d + 1)) (MvPolynomial.X (finSuccAboveEquiv 0 j)) =
          coordRatio k (0 : Fin (d + 1)) j.succ := by
        change coordFromPoly k (0 : Fin (d + 1)) (MvPolynomial.X _) = _
        simp [coordFromPoly, hj]
      rw [← hX]
      simp [standardAffineRingIso, x, standardAffineTuple]

private instance standardAffineChart_open (k : Type u) [Field k] (d : ℕ) :
    IsOpenImmersion (standardAffineChart k d) := by
  rw [standardAffineChart_eq]
  let _ : IsIso (Spec.map (CommRingCat.ofHom (standardAffineRingIso k d).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (standardAffineRingIso k d).toCommRingCatIso.op).hom)
  let _ : IsOpenImmersion (coordChart k d 0) := (coordCover k d).map_prop (0 : Fin (d+1))
  infer_instance

private theorem standardAffineChart_range (k : Type u) [Field k] (d : ℕ) :
    (standardAffineChart k d).opensRange =
      Proj.basicOpen (polyGrading k (Fin (d + 1))) (MvPolynomial.X 0) := by
  let e := Scheme.Spec.mapIso (standardAffineRingIso k d).toCommRingCatIso.op
  have hs : Function.Surjective e.hom := fun z =>
    ⟨e.inv z, congrArg (fun f : Spec (.of (coordAway k (0 : Fin (d+1)))) ⟶ _ => f z) e.inv_hom_id⟩
  apply SetLike.coe_injective
  change Set.range (standardAffineChart k d) = _
  rw [standardAffineChart_eq]
  exact (Function.Surjective.range_comp hs (coordChart k d 0)).trans (congrArg SetLike.coe (Proj.opensRange_awayι _ _ _ _))

private theorem changedChart_range (k : Type u) [Field k] (d : ℕ)
    (p q : polyGrading k (Fin (d + 1)) →+*ᵍ polyGrading k (Fin (d + 1)))
    (h : p.comp q = GradedRingHom.id _) (h' : q.comp p = GradedRingHom.id _)
    (r : MvPolynomial (Fin (d+1)) k) (hr : p r = MvPolynomial.X 0) :
    (standardAffineChart k d ≫ (gradedProjectiveIso k d p q h h').hom).opensRange =
      Proj.basicOpen (polyGrading k (Fin (d + 1))) r := by
  let e := gradedProjectiveIso k d p q h h'
  have he : e.hom ⁻¹ᵁ Proj.basicOpen (polyGrading k (Fin (d+1))) r =
      (standardAffineChart k d).opensRange := by
    change Proj.map p _ ⁻¹ᵁ _ = _
    rw [Proj.map_preimage_basicOpen, hr, standardAffineChart_range]
  apply SetLike.coe_injective
  change Set.range (e.hom ∘ standardAffineChart k d) = _
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change standardAffineChart k d z ∈ e.hom ⁻¹ᵁ Proj.basicOpen _ r
    rw [he]
    exact ⟨z, rfl⟩
  · intro hx
    let w := e.inv x
    have hw : e.hom w = x := congrArg (fun f : (projectiveSpace k d).left ⟶ _ => f x) e.inv_hom_id
    have hmem : w ∈ e.hom ⁻¹ᵁ Proj.basicOpen _ r := by
      change e.hom w ∈ Proj.basicOpen _ r
      rwa [hw]
    rw [he] at hmem
    change w ∈ Set.range (standardAffineChart k d) at hmem
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, (congrArg e.hom hz).trans hw⟩

set_option maxHeartbeats 1000000 in
private theorem linePair_descend_of_local_squares (k : Type u) [Field k]
    (𝒰 : (projectiveSpace k 2).left.OpenCover)
    (e : ∀ i : 𝒰.I₀, Spec (.of (pairRing k)) ≅ pullback (linePairQuotient k) (𝒰.f i))
    (c : ∀ i : 𝒰.I₀, Spec (.of (pairRing k)) ≅ 𝒰.X i)
    (h : ∀ i, (e i).hom ≫ pullback.snd (linePairQuotient k) (𝒰.f i) =
      Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom) ≫ (c i).hom)
    (hs : ∀ i, Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom) ≫ (e i).hom ≫
      pullback.fst (linePairQuotient k) (𝒰.f i) =
      (e i).hom ≫ pullback.fst (linePairQuotient k) (𝒰.f i) ≫ linePairSwap k)
    {T : Scheme.{u}} (f : linePair k ⟶ T) (hf : linePairSwap k ≫ f = f) :
    ∃! g : (projectiveSpace k 2).left ⟶ T, linePairQuotient k ≫ g = f := by
  let q := linePairQuotient k
  let a₀ := CommRingCat.ofHom (sumProduct k).toRingHom
  let a := Spec.map a₀
  have hff := (flat_and_surjective_SpecMap_iff a₀).2 (sumProduct_faithfullyFlat k)
  letI : Flat a := hff.1
  letI : Surjective a := hff.2
  have he (i : 𝒰.I₀) : pullback.snd q (𝒰.f i) = (e i).inv ≫ a ≫ (c i).hom := by
    rw [← h i, Iso.inv_hom_id_assoc]
  apply descend_openCover q 𝒰 f
  · intro i
    rw [he]
    infer_instance
  · intro i
    rw [he]
    infer_instance
  · intro i
    let b := pullback.fst q (𝒰.f i)
    have hi : Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom) ≫
        ((e i).hom ≫ b ≫ f) = (e i).hom ≫ b ≫ f := by
      have ht := congrArg (fun m : Spec (.of (pairRing k)) ⟶ linePair k => m ≫ f) (hs i)
      simpa only [Category.assoc, hf, b, q] using ht
    obtain ⟨t, ht, -⟩ := sumProduct_quotient k ((e i).hom ≫ b ≫ f) hi
    refine ⟨(c i).inv ≫ t, ?_⟩
    change pullback.snd q (𝒰.f i) ≫ _ = b ≫ f
    apply (cancel_epi (e i).hom).mp
    rw [← Category.assoc, h i, Category.assoc, Iso.hom_inv_id_assoc]
    exact ht

private theorem powerTwoIso_swap (k : Type u) [Field k] :
    (permute (projectiveSpace k 1) (Equiv.swap (0 : Fin 2) 1)).left ≫ (powerTwoIsoLinePair k).hom.left =
      (powerTwoIsoLinePair k).hom.left ≫ linePairSwap k := by
  let C := projectiveSpace k 1
  let π (i : Fin 2) := Pi.π (fun _ : Fin 2 => C) i
  let E : (cartesianPower C 2).left ⟶ linePair k := (powerTwoIsoLinePair k).hom.left
  let P := (permute C (Equiv.swap (0 : Fin 2) 1)).left
  have h₀ : E ≫ (pullback.fst _ _ : linePair k ⟶ _) = (π 0).left :=
    pullback.lift_fst _ _ _
  have h₁ : E ≫ (pullback.snd _ _ : linePair k ⟶ _) = (π 1).left :=
    pullback.lift_snd _ _ _
  have hp (i : Fin 2) : permute C (Equiv.swap (0 : Fin 2) 1) ≫ π i = π (Equiv.swap (0 : Fin 2) 1 i) :=
    Pi.lift_π _ _
  change P ≫ E = E ≫ linePairSwap k
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) h₀).trans
      ((congrArg Over.Hom.left (hp 0)).trans
        (h₁.symm.trans ((congrArg (E ≫ ·) (pullback.lift_fst _ _ _).symm).trans
          (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) h₁).trans
      ((congrArg Over.Hom.left (hp 1)).trans
        (h₀.symm.trans ((congrArg (E ≫ ·) (pullback.lift_snd _ _ _).symm).trans
          (Category.assoc _ _ _).symm))))

set_option maxHeartbeats 1000000 in
private theorem projectiveLineSquare_descend (k : Type u) [Field k]
    (h : ∀ (T : Scheme.{u}) (f : linePair k ⟶ T), linePairSwap k ≫ f = f →
      ∃! g : (projectiveSpace k 2).left ⟶ T, linePairQuotient k ≫ g = f)
    (T : Over (Spec (.of k))) (f : cartesianPower (projectiveSpace k 1) 2 ⟶ T)
    (hf : ∀ σ, permute (projectiveSpace k 1) σ ≫ f = f) :
    ∃! g : projectiveSpace k 2 ⟶ T, projectiveLineSquare k ≫ g = f := by
  let e := powerTwoIsoLinePair k
  let E : (cartesianPower (projectiveSpace k 1) 2).left ≅ linePair k :=
    (Over.forget (Spec (.of k))).mapIso e
  let a : linePair k ⟶ T.left := E.inv ≫ f.left
  have hswap : linePairSwap k ≫ a = a := by
    have he : (permute (projectiveSpace k 1) (Equiv.swap (0 : Fin 2) 1)).left ≫ E.hom =
        E.hom ≫ linePairSwap k := powerTwoIso_swap k
    have hc : linePairSwap k ≫ E.inv =
        E.inv ≫ (permute (projectiveSpace k 1) (Equiv.swap (0 : Fin 2) 1)).left := by
      apply (cancel_epi E.hom).mp
      rw [← Category.assoc, ← he, Category.assoc, E.hom_inv_id, Category.comp_id,
        E.hom_inv_id_assoc]
    change linePairSwap k ≫ E.inv ≫ f.left = _
    rw [← Category.assoc, hc, Category.assoc]
    exact congrArg (E.inv ≫ ·) (congrArg Over.Hom.left (hf (Equiv.swap (0 : Fin 2) 1)))
  obtain ⟨b, hb, hu⟩ := h T.left a hswap
  have hs : b ≫ T.hom = (projectiveSpace k 2).hom := by
    have ha : linePairQuotient k ≫ (b ≫ T.hom) = (linePairOver k).hom := by
      rw [← Category.assoc, hb]
      change (E.inv ≫ f.left) ≫ T.hom = _
      rw [Category.assoc, Over.w f]
      exact Over.w e.inv
    have hinv : linePairSwap k ≫ (linePairOver k).hom = (linePairOver k).hom := by
      rw [← linePairQuotient_over k, ← Category.assoc, linePairQuotient_swap]
    obtain ⟨d, hd, hdu⟩ := h (Spec (.of k)) (linePairOver k).hom hinv
    exact (hdu _ ha).trans (hdu _ (linePairQuotient_over k)).symm
  refine ⟨Over.homMk b hs, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    change E.hom ≫ linePairQuotient k ≫ b = f.left
    rw [hb]
    change E.hom ≫ E.inv ≫ f.left = f.left
    rw [E.hom_inv_id_assoc]
  · intro d hd
    apply Over.OverMorphism.ext
    apply hu
    have he := congrArg Over.Hom.left hd
    change (E.hom ≫ linePairQuotient k) ≫ d.left = f.left at he
    rw [Category.assoc] at he
    apply (cancel_epi E.hom).mp
    rw [he]
    change f.left = E.hom ≫ E.inv ≫ f.left
    rw [E.hom_inv_id_assoc]

private theorem tuplePair_natural (k : Type u) [Field k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (f : R →ₐ[k] S)
    (x y : Fin 2 → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (hf : Ideal.span (Set.range (f ∘ x)) = ⊤) (hg : Ideal.span (Set.range (f ∘ y)) = ⊤) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ tuplePair k x y hx hy =
      tuplePair k (f ∘ x) (f ∘ y) hf hg := by
  apply pullback.hom_ext
  · let π : linePair k ⟶ (projectiveSpace k 1).left := pullback.fst _ _
    let p := Spec.map (CommRingCat.ofHom f.toRingHom)
    change (p ≫ tuplePair k x y hx hy) ≫ π = tuplePair k (f ∘ x) (f ∘ y) hf hg ≫ π
    exact (Category.assoc p (tuplePair k x y hx hy) π).trans
      ((congrArg (p ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((affineTuple_natural k f 1 x hx hf).trans (pullback.lift_fst _ _ _).symm))
  · let π : linePair k ⟶ (projectiveSpace k 1).left := pullback.snd _ _
    let p := Spec.map (CommRingCat.ofHom f.toRingHom)
    change (p ≫ tuplePair k x y hx hy) ≫ π = tuplePair k (f ∘ x) (f ∘ y) hf hg ≫ π
    exact (Category.assoc p (tuplePair k x y hx hy) π).trans
      ((congrArg (p ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((affineTuple_natural k f 1 y hy hg).trans (pullback.lift_snd _ _ _).symm))

set_option maxHeartbeats 1000000 in
private theorem linePairQuotient_eval (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤)
    (hxy : Ideal.span (Set.range (pairCoefficients x y)) = ⊤) :
    tuplePair k x y hx hy ≫ linePairQuotient k = affineTuple k 2 (pairCoefficients x y) hxy := by
  let a : Fin 2 × Fin 2 → R := fun ij => x ij.1 * y ij.2
  apply spec_hom_ext_away a (pairTupleCover_span x y hx hy)
  intro ij
  let A := Localization.Away (a ij)
  let f : R →ₐ[k] A := IsScalarTower.toAlgHom k R A
  let p := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hunit : IsUnit (f (x ij.1) * f (y ij.2)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (a ij)
  have hi : IsUnit ((f ∘ x) ij.1) := isUnit_of_mul_isUnit_left hunit
  have hj : IsUnit ((f ∘ y) ij.2) := isUnit_of_mul_isUnit_right hunit
  let hf := affineTuple_span_of_unit hi
  let hg := affineTuple_span_of_unit hj
  let hh := pairCoefficients_span_general (f ∘ x) (f ∘ y) hf hg
  have hn := pairCoefficients_map f.toRingHom x y
  have hspan : Ideal.span (Set.range (f ∘ pairCoefficients x y)) = ⊤ := by
    rw [show f ∘ pairCoefficients x y = _ from hn]
    exact hh
  change p ≫ tuplePair k x y hx hy ≫ linePairQuotient k = p ≫ affineTuple k 2 _ hxy
  rw [← Category.assoc, tuplePair_natural k f x y hx hy hf hg,
    linePairQuotient_eval_units k (f ∘ x) (f ∘ y) hf hg hh ij.1 ij.2 hi hj,
    affineTuple_natural k f 2 _ hxy hspan]
  exact affineTuple_congr k 2 hh hspan hn.symm

section

open scoped Polynomial

private def bivariateTruncationAlg (k : Type u) [Field k] (n : ℕ) :
    PowerSeries (PowerSeries k) →ₐ[k] bivariateStage k n :=
  ((AdicCompletion.evalₐ (MvPolynomial.idealOfVars (Option Unit) k) (n + 1)).restrictScalars k).comp
    (((MvPowerSeries.toAdicCompletionAlgEquiv (Option Unit) k).toAlgHom.restrictScalars k).comp
      (MvPowerSeries.optionEquivLeft Unit k).symm.toAlgHom)

private def orderedFirstAlg (k : Type u) [Field k] :
    (PowerSeries k)[X] →ₐ[k] branchRing k where
  toRingHom := orderedFirst k
  commutes' c := by
    change orderedFirst k (Polynomial.C (algebraMap k (PowerSeries k) c)) = _
    simp [orderedFirst]
    change (1 : PowerSeries k) ⊗ₜ[k] (algebraMap k (PowerSeries k) c) =
      (algebraMap k (PowerSeries k) c) ⊗ₜ[k] (1 : PowerSeries k)
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

private def orderedSecondAlg (k : Type u) [Field k] :
    (PowerSeries k)[X] →ₐ[k] branchRing k where
  toRingHom := orderedSecond k
  commutes' c := by
    change orderedSecond k (Polynomial.C (algebraMap k (PowerSeries k) c)) = _
    simp [orderedSecond]

private def directionalComparison (k : Type u) [Field k]
    (s : (PowerSeries k)[X] →ₐ[k] branchRing k)
    (stage : ∀ n, (seriesQuotient k n)[X] →+* bivariateStage k n)
    (hs : ∀ n, (stage n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp s.toRingHom))
    (n : ℕ) : (seriesQuotient k n)[X] →ₐ[k] bivariateStage k n where
  toRingHom := stage n
  commutes' c := by
    have he : (directionalReduce k n) (algebraMap k (PowerSeries k)[X] c) =
        algebraMap k (seriesQuotient k n)[X] c :=
      (Polynomial.mapAlgHom (seriesReduce k n)).commutes c
    rw [← he]
    have h := DFunLike.congr_fun (hs n) (algebraMap k (PowerSeries k)[X] c)
    exact h.trans (((bivariateTruncationAlg k n).comp ((powerSeriesTensor k).comp s)).commutes c)

private theorem directionalComparison_fac (k : Type u) [Field k]
    (s : (PowerSeries k)[X] →ₐ[k] branchRing k)
    (stage : ∀ n, (seriesQuotient k n)[X] →+* bivariateStage k n)
    (hs : ∀ n, (stage n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp s.toRingHom))
    (n : ℕ) :
    relativeLinePolynomialPoint k (directionalComparison k s stage hs n) ≫
        (directionalCocone k).ι.app n =
      (iteratedSeriesCocone k).ι.app n ≫ powerSeriesDominant k ≫
        relativeLinePolynomialPoint k s := by
  rw [iteratedSeriesCocone_leg]
  change relativeLinePolynomialPoint k (directionalComparison k s stage hs n) ≫
      relativeLineMap k (seriesReduce k n) =
    Spec.map (CommRingCat.ofHom (bivariateTruncation k n)) ≫
      Spec.map (CommRingCat.ofHom (powerSeriesTensor k).toRingHom) ≫
        relativeLinePolynomialPoint k s
  rw [relativeLinePolynomialPoint_changeBase, ← Category.assoc, ← Spec.map_comp]
  let a := (bivariateTruncationAlg k n).comp (powerSeriesTensor k)
  have ha : CommRingCat.ofHom (powerSeriesTensor k).toRingHom ≫
      CommRingCat.ofHom (bivariateTruncation k n) = CommRingCat.ofHom a.toRingHom := rfl
  rw [ha, relativeLinePolynomialPoint_comp]
  apply congrArg (relativeLinePolynomialPoint k)
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun (hs n) x

end

private theorem appKer_pow_eq_bot {X₀ X : Scheme.{u}} (e : X₀ ⟶ X) [QuasiCompact e]
    (n : ℕ) (he : e.ker ^ n = ⊥) (U : X.Opens) :
    RingHom.ker (e.app U).hom ^ n = ⊥ := by
  apply le_antisymm _ bot_le
  intro s hs
  change s = 0
  apply X.IsSheaf.section_ext
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨V, hVU, hxV, ?_⟩
  let r := X.presheaf.map (homOfLE hVU).op
  have h₁ : Ideal.map r.hom (RingHom.ker (e.app U).hom) ≤ e.ker.ideal ⟨V,hV⟩ := by
    rw [e.ker_apply]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (e.app V).hom (r.hom a) = 0
    have hh := e.naturality (homOfLE hVU).op
    change r ≫ e.app V = e.app U ≫ _ at hh
    rw [← CommRingCat.comp_apply, hh, CommRingCat.comp_apply, RingHom.mem_ker.mp ha, map_zero]
  have h₂ : Ideal.map r.hom (RingHom.ker (e.app U).hom ^ n) ≤ (e.ker ^ n).ideal ⟨V,hV⟩ := by
    rw [Ideal.map_pow, Scheme.IdealSheafData.ideal_pow]
    exact pow_le_pow_left' h₁ n
  have hz := h₂ (Ideal.mem_map_of_mem r.hom hs)
  rw [he] at hz
  change r.hom s = r.hom 0
  simpa using hz

private theorem thickening_pow_le_ker {X₀ X Z Y : Scheme.{u}} (e : X₀ ⟶ X) [QuasiCompact e]
    (f : X ⟶ Y) [QuasiCompact f] (j : Z ⟶ Y) (n : ℕ) (he : e.ker ^ n = ⊥)
    (g : X₀ ⟶ Z) (h : e ≫ f = g ≫ j) :
    j.ker ^ n ≤ f.ker := by
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, f.ker_apply]
  apply Ideal.map_le_iff_le_comap.mp
  change Ideal.map (f.app U).hom (j.ker.ideal U ^ n) ≤ ⊥
  rw [Ideal.map_pow]
  have h₁ : Ideal.map (f.app U).hom (j.ker.ideal U) ≤
      RingHom.ker (e.app (f ⁻¹ᵁ U)).hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    have hh := congrArg (fun a : X₀ ⟶ Y => RingHom.ker (a.app U).hom) h
    have hs' : s ∈ RingHom.ker ((g ≫ j).app U).hom := by
      change (g.app (j ⁻¹ᵁ U)).hom ((j.app U).hom s) = 0
      rw [RingHom.mem_ker.mp (j.ideal_ker_le _ hs), map_zero]
    change (e.app (f ⁻¹ᵁ U)).hom ((f.app U).hom s) = 0
    have ht : s ∈ RingHom.ker ((e ≫ f).app U).hom := by rw [hh]; exact hs'
    exact RingHom.mem_ker.mp ht
  have h₂ := pow_le_pow_left' h₁ n
  rwa [appKer_pow_eq_bot e n he] at h₂

private def thickeningLift {X₀ X Z Y : Scheme.{u}} (e : X₀ ⟶ X) [QuasiCompact e]
    (f : X ⟶ Y) [QuasiCompact f] (j : Z ⟶ Y) (n : ℕ)
    (he : e.ker ^ (n + 1) = ⊥) (g : X₀ ⟶ Z) (h : e ≫ f = g ≫ j) :
    X ⟶ (thickenings j).obj n := by
  let I : Y.IdealSheafData := j.ker ^ (n + 1)
  change X ⟶ I.subscheme
  let _ : IsClosedImmersion I.subschemeι := inferInstance
  exact IsClosedImmersion.lift I.subschemeι f
    (I.ker_subschemeι.symm ▸ thickening_pow_le_ker e f j (n + 1) he g h)

private theorem thickeningLift_fac {X₀ X Z Y : Scheme.{u}} (e : X₀ ⟶ X) [QuasiCompact e]
    (f : X ⟶ Y) [QuasiCompact f] (j : Z ⟶ Y) (n : ℕ)
    (he : e.ker ^ (n + 1) = ⊥) (g : X₀ ⟶ Z) (h : e ≫ f = g ≫ j) :
    thickeningLift e f j n he g h ≫ (thickeningLegs j).app n = f := by
  let I : Y.IdealSheafData := j.ker ^ (n + 1)
  let _ : IsClosedImmersion I.subschemeι := inferInstance
  change IsClosedImmersion.lift I.subschemeι f _ ≫ I.subschemeι = f
  exact IsClosedImmersion.lift_fac _ _ _

private def thickeningFactorDiagram {X Y : Scheme.{u}} (j : X ⟶ Y)
    {G : ℕ ⥤ Scheme.{u}} (f : G ⟶ (Functor.const ℕ).obj Y)
    (g : G.obj 0 ⟶ X) (hg : g ≫ j = f.app 0)
    (hqe : ∀ n, QuasiCompact (G.map (homOfLE (Nat.zero_le n))))
    (hqf : ∀ n, QuasiCompact (f.app n))
    (he : ∀ n, (G.map (homOfLE (Nat.zero_le n))).ker ^ (n + 1) = ⊥) :
    G ⟶ thickenings j := by
  let F (n : ℕ) : G.obj n ⟶ (thickenings j).obj n := by
    let _ := hqe n
    let _ := hqf n
    exact thickeningLift (G.map (homOfLE (Nat.zero_le n))) (f.app n) j n (he n) g
      ((f.naturality (homOfLE (Nat.zero_le n))).trans
        ((Category.comp_id (f.app 0)).trans hg.symm))
  have hF (n : ℕ) : F n ≫ (thickeningLegs j).app n = f.app n := by
    dsimp only [F]
    apply thickeningLift_fac
  refine ⟨F, ?_⟩
  intro n m a
  let ι (n : ℕ) : (thickenings j).obj n ⟶ Y := (thickeningLegs j).app n
  let J : Y.IdealSheafData := j.ker ^ (m + 1)
  letI : Mono (ι m) := inferInstanceAs (Mono J.subschemeι)
  have ha : (thickenings j).map a ≫ ι m = ι n :=
    ((thickeningLegs j).naturality a).trans (Category.comp_id (ι n))
  apply (cancel_mono (ι m)).mp
  calc
    (G.map a ≫ F m) ≫ ι m = G.map a ≫ f.app m :=
      (Category.assoc _ _ _).trans (congrArg (G.map a ≫ ·) (hF m))
    _ = f.app n := (f.naturality a).trans (Category.comp_id (f.app n))
    _ = (F n ≫ (thickenings j).map a) ≫ ι m :=
      (hF n).symm.trans ((congrArg (F n ≫ ·) ha.symm).trans (Category.assoc _ _ _).symm)

set_option maxHeartbeats 1000000 in
private theorem thickeningFactorDiagram_fac {X Y : Scheme.{u}} (j : X ⟶ Y)
    {G : ℕ ⥤ Scheme.{u}} (f : G ⟶ (Functor.const ℕ).obj Y)
    (g : G.obj 0 ⟶ X) (hg : g ≫ j = f.app 0)
    (hqe : ∀ n, QuasiCompact (G.map (homOfLE (Nat.zero_le n))))
    (hqf : ∀ n, QuasiCompact (f.app n))
    (he : ∀ n, (G.map (homOfLE (Nat.zero_le n))).ker ^ (n + 1) = ⊥) :
    thickeningFactorDiagram j f g hg hqe hqf he ≫ thickeningLegs j = f := by
  apply NatTrans.ext
  funext n
  let _ := hqe n
  let _ := hqf n
  have h : G.map (homOfLE (Nat.zero_le n)) ≫ f.app n = g ≫ j :=
    (f.naturality (homOfLE (Nat.zero_le n))).trans
      ((Category.comp_id (f.app 0)).trans hg.symm)
  change thickeningLift (G.map (homOfLE (Nat.zero_le n))) (f.app n) j n (he n) g h ≫
    (thickeningLegs j).app n = f.app n
  exact thickeningLift_fac _ _ _ _ _ _ _

/- Three affine charts suffice for pairs of roots. Each omits a different
point of the projective line, so at least one chart contains both roots.
The corresponding coefficient charts reduce descent to the affine case. -/
private def rootChartTuple (k : Type u) [Field k] (i : Fin 3) (t : pairRing k) : Fin 2 → pairRing k :=
  ![![1, t], ![t, 1], ![1 - t, t]] i

private def coefficientChartTuple (k : Type u) [Field k] (i : Fin 3) : Fin 3 → pairRing k :=
  let s := (MvPolynomial.X 0 : pairRing k)
  let p := (MvPolynomial.X 1 : pairRing k)
  ![![1, s, p], ![p, s, 1], ![1 - s + p, s - 2 * p, p]] i

private theorem rootChartTuple_span (k : Type u) [Field k] (i : Fin 3) (t : pairRing k) :
    Ideal.span (Set.range (rootChartTuple k i t)) = ⊤ := by
  fin_cases i
  · exact affineTuple_span_of_unit (i := 0) isUnit_one
  · exact affineTuple_span_of_unit (i := 1) isUnit_one
  · let I := Ideal.span (Set.range (rootChartTuple k 2 t))
    have h₀ : 1 - t ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have h₁ : t ∈ I := Ideal.subset_span ⟨1, rfl⟩
    exact (Ideal.eq_top_iff_one I).2 (by simpa using I.add_mem h₀ h₁)

private theorem coefficientChartTuple_span (k : Type u) [Field k] (i : Fin 3) :
    Ideal.span (Set.range (coefficientChartTuple k i)) = ⊤ := by
  fin_cases i
  · exact affineTuple_span_of_unit (i := 0) isUnit_one
  · exact affineTuple_span_of_unit (i := 2) isUnit_one
  · let I := Ideal.span (Set.range (coefficientChartTuple k 2))
    let s := (MvPolynomial.X 0 : pairRing k)
    let p := (MvPolynomial.X 1 : pairRing k)
    have h₀ : 1 - s + p ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have h₁ : s - 2 * p ∈ I := Ideal.subset_span ⟨1, rfl⟩
    have h₂ : p ∈ I := Ideal.subset_span ⟨2, rfl⟩
    have h : (1 - s + p) + (s - 2 * p) + p = 1 := by ring
    exact (Ideal.eq_top_iff_one I).2 (h ▸ I.add_mem (I.add_mem h₀ h₁) h₂)

private def orderedChart (k : Type u) [Field k] (i : Fin 3) : Spec (.of (pairRing k)) ⟶ linePair k :=
  tuplePair k (rootChartTuple k i (MvPolynomial.X 0)) (rootChartTuple k i (MvPolynomial.X 1))
    (rootChartTuple_span k i _) (rootChartTuple_span k i _)

private def coefficientChart (k : Type u) [Field k] (i : Fin 3) :
    Spec (.of (pairRing k)) ⟶ (projectiveSpace k 2).left :=
  affineTuple k 2 (coefficientChartTuple k i) (coefficientChartTuple_span k i)

private theorem orderedChart_coefficients (k : Type u) [Field k] (i : Fin 3) :
    ((sumProduct k) ∘ coefficientChartTuple k i) =
      pairCoefficients (rootChartTuple k i (MvPolynomial.X 0))
        (rootChartTuple k i (MvPolynomial.X 1)) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [sumProduct, coefficientChartTuple, rootChartTuple, pairCoefficients, two_mul] <;> ring

private theorem orderedChart_quotient (k : Type u) [Field k] (i : Fin 3) :
    orderedChart k i ≫ linePairQuotient k =
      Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom) ≫ coefficientChart k i := by
  let x := rootChartTuple k i (MvPolynomial.X 0)
  let y := rootChartTuple k i (MvPolynomial.X 1)
  let hh := pairCoefficients_span_general x y (rootChartTuple_span k i _) (rootChartTuple_span k i _)
  have ht : Ideal.span (Set.range ((sumProduct k) ∘ coefficientChartTuple k i)) = ⊤ := by
    rw [orderedChart_coefficients]
    exact hh
  change tuplePair k x y _ _ ≫ linePairQuotient k = _ ≫ affineTuple k 2 (coefficientChartTuple k i) _
  rw [linePairQuotient_eval k x y _ _ hh, affineTuple_natural k (sumProduct k) 2 _ _ ht]
  exact affineTuple_congr k 2 hh ht (orderedChart_coefficients k i).symm

private def coefficientChartDenominator (k : Type u) [Field k] : Fin 3 → MvPolynomial (Fin 3) k :=
  ![MvPolynomial.X 0, MvPolynomial.X 2, MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2]

private theorem coefficientChart_covers (k : Type u) [Field k] (x : (projectiveSpace k 2).left) :
    ∃ i, x ∈ Proj.basicOpen (polyGrading k (Fin 3)) (coefficientChartDenominator k i) := by
  by_contra h
  push_neg at h
  let I := x.asHomogeneousIdeal.toIdeal
  have h₀ : MvPolynomial.X 0 ∈ I := not_not.mp (h 0)
  have h₂ : MvPolynomial.X 2 ∈ I := not_not.mp (h 1)
  have hsum : MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 ∈ I := not_not.mp (h 2)
  have h₁ : MvPolynomial.X 1 ∈ I := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using I.sub_mem (I.sub_mem hsum h₂) h₀
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((coord_cover_eq_top k 2).ge (show x ∈ (⊤ : (projectiveSpace k 2).left.Opens) from trivial))
  apply hi
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem affineTuple_map_graded_homogeneous (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (d e : ℕ) (x : Fin (d + 1) → R) (y : Fin (e + 1) → R)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (p : polyGrading k (Fin (e + 1)) →+*ᵍ polyGrading k (Fin (d + 1)))
    (hp : (polyGrading k (Fin (d + 1)))₊ ≤ (polyGrading k (Fin (e + 1)))₊.map p)
    (he : (tupleEval k d x).comp p.toRingHom = tupleEval k e y)
    (t : MvPolynomial (Fin (e + 1)) k) (ht : t ∈ polyGrading k _ 1)
    (hin : IsUnit (tupleEval k e y t)) :
    affineTuple k d x hx ≫ Proj.map p hp = affineTuple k e y hy := by
  let t' := p t
  have ht' : t' ∈ polyGrading k (Fin (d + 1)) 1 := p.2 ht
  have hout : IsUnit (tupleEval k d x t') := by
    have h := DFunLike.congr_fun he t
    change tupleEval k d x t' = tupleEval k e y t at h
    rwa [h]
  let A := Localization.Away t
  let B := Localization.Away t'
  let a := Localization.awayLift (tupleEval k e y) t hin
  let b := Localization.awayLift (tupleEval k d x) t' hout
  let v : A →+* B := IsLocalization.map (M := Submonoid.powers t) (T := Submonoid.powers t') B
    p.toRingHom (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]; exact le_rfl)
  have hv : b.comp v = a := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    rw [RingHom.comp_assoc, IsLocalization.map_comp, ← RingHom.comp_assoc,
      IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
    exact he
  have hring :
      (b.comp (algebraMap (Away (polyGrading k (Fin (d + 1))) t') B)).comp
          (Away.map p t) = a.comp (algebraMap (Away (polyGrading k (Fin (e + 1))) t) A) := by
    rw [← hv, RingHom.comp_assoc, RingHom.comp_assoc]
    congr 1
    apply RingHom.ext
    intro z
    obtain ⟨n, w, hw, rfl⟩ := z.mk_surjective _ ht
    rw [RingHom.comp_apply, RingHom.comp_apply, Away.map_mk]
    change (Away.mk _ ht' n (p w) (p.2 hw)).val =
      v (Away.mk _ ht n w hw).val
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk']
    change _ = IsLocalization.map _ p.toRingHom _ (IsLocalization.mk' _ _ _)
    rw [IsLocalization.map_mk']
    congr 1
    apply Subtype.ext
    exact (map_pow p t n).symm
  have h₁ := affineTuple_away k d x hx t' ht' hout
  have h₂ := affineTuple_away k e y hy t ht hin
  change affineTuple k d x hx ≫ Proj.map p hp = affineTuple k e y hy
  refine (congrArg (fun m : Spec (.of R) ⟶ (projectiveSpace k d).left =>
    m ≫ Proj.map p hp) h₁).trans (?_ : _ = _)
  refine Eq.trans ?_ h₂.symm
  have hmap := Proj.awayι_comp_map p hp Nat.zero_lt_one t ht
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hmap).trans ?_)
  rw [← Spec.map_comp_assoc]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι _ t ht Nat.zero_lt_one) hring

private def rootDenominator (k : Type u) [Field k] : Fin 3 → MvPolynomial (Fin 2) k :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]

private def rootChange (k : Type u) [Field k] (i : Fin 3) (inv : Bool) :
    Fin 2 → MvPolynomial (Fin 2) k :=
  let z := MvPolynomial.X 0
  let t := MvPolynomial.X 1
  ![![z, t], ![t, z], ![if inv then z + t else z - t, t]] i

private theorem rootChange_mem (k : Type u) [Field k] (i : Fin 3) (inv : Bool) (r : Fin 2) :
    rootChange k i inv r ∈ polyGrading k (Fin 2) 1 := by
  cases inv <;> fin_cases i <;> fin_cases r <;>
    simp only [rootChange, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Bool.false_eq_true, if_false, if_true] <;>
    first | exact coord_mem k _ | exact (polyGrading k (Fin 2) 1).add_mem (coord_mem k _) (coord_mem k _) |
      exact (polyGrading k (Fin 2) 1).sub_mem (coord_mem k _) (coord_mem k _)

private def coefficientChange (k : Type u) [Field k] (i : Fin 3) (inv : Bool) :
    Fin 3 → MvPolynomial (Fin 3) k :=
  let z := MvPolynomial.X 0
  let s := MvPolynomial.X 1
  let p := MvPolynomial.X 2
  ![![z, s, p], ![p, s, z],
    if inv then ![z + s + p, s + (p + p), p] else ![z - s + p, s - (p + p), p]] i

private theorem coefficientChange_mem (k : Type u) [Field k] (i : Fin 3) (inv : Bool) (r : Fin 3) :
    coefficientChange k i inv r ∈ polyGrading k (Fin 3) 1 := by
  let I := polyGrading k (Fin 3) 1
  have add {a b : MvPolynomial (Fin 3) k} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I := I.add_mem ha hb
  have sub {a b : MvPolynomial (Fin 3) k} (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I := I.sub_mem ha hb
  have X (i : Fin 3) : MvPolynomial.X i ∈ I := coord_mem k i
  cases inv <;> fin_cases i <;> fin_cases r <;>
    simp only [coefficientChange, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Bool.false_eq_true, if_false, if_true] <;>
    solve_by_elim

private theorem linearGradedMap_inverse (k : Type u) [Field k] (d : ℕ)
    (x y : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k)
    (hx : ∀ i, x i ∈ polyGrading k _ 1) (hy : ∀ i, y i ∈ polyGrading k _ 1)
    (h : ∀ i, MvPolynomial.aeval x (y i) = MvPolynomial.X i) :
    (linearGradedMap k d x hx).comp (linearGradedMap k d y hy) = GradedRingHom.id _ := by
  have e : (MvPolynomial.aeval x).comp (MvPolynomial.aeval y) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using h i
  exact GradedRingHom.ext (fun z => DFunLike.congr_fun e z)

private theorem rootChange_inverse (k : Type u) [Field k] (i : Fin 3) (inv : Bool) :
    (linearGradedMap k 1 (rootChange k i inv) (rootChange_mem k i inv)).comp
      (linearGradedMap k 1 (rootChange k i (!inv)) (rootChange_mem k i (!inv))) =
      GradedRingHom.id _ := by
  apply linearGradedMap_inverse
  intro r
  cases inv <;> fin_cases i <;> fin_cases r <;>
    simp [rootChange] <;> ring

private theorem coefficientChange_inverse (k : Type u) [Field k] (i : Fin 3) (inv : Bool) :
    (linearGradedMap k 2 (coefficientChange k i inv) (coefficientChange_mem k i inv)).comp
      (linearGradedMap k 2 (coefficientChange k i (!inv)) (coefficientChange_mem k i (!inv))) =
      GradedRingHom.id _ := by
  apply linearGradedMap_inverse
  intro r
  cases inv <;> fin_cases i <;> fin_cases r <;>
    simp [coefficientChange] <;> ring

private def rootChartIso (k : Type u) [Field k] (i : Fin 3) :
    (projectiveSpace k 1).left ≅ (projectiveSpace k 1).left :=
  gradedProjectiveIso k 1 (linearGradedMap k 1 _ (rootChange_mem k i false))
    (linearGradedMap k 1 _ (rootChange_mem k i true))
    (rootChange_inverse k i false) (rootChange_inverse k i true)

private def coefficientChartIso (k : Type u) [Field k] (i : Fin 3) :
    (projectiveSpace k 2).left ≅ (projectiveSpace k 2).left :=
  gradedProjectiveIso k 2 (linearGradedMap k 2 _ (coefficientChange_mem k i false))
    (linearGradedMap k 2 _ (coefficientChange_mem k i true))
    (coefficientChange_inverse k i false) (coefficientChange_inverse k i true)

private def rootChart (k : Type u) [Field k] (i : Fin 3) :
    Spec (.of (MvPolynomial (Fin 1) k)) ⟶ (projectiveSpace k 1).left :=
  standardAffineChart k 1 ≫ (rootChartIso k i).hom

private instance rootChart_open (k : Type u) [Field k] (i : Fin 3) :
    IsOpenImmersion (rootChart k i) := by
  unfold rootChart
  infer_instance

private theorem rootChart_range (k : Type u) [Field k] (i : Fin 3) :
    (rootChart k i).opensRange = Proj.basicOpen (polyGrading k (Fin 2)) (rootDenominator k i) := by
  unfold rootChart rootChartIso
  apply changedChart_range
  change MvPolynomial.aeval (rootChange k i false) (rootDenominator k i) = MvPolynomial.X 0
  fin_cases i <;> simp [rootChange, rootDenominator]

private theorem rootDenominator_mem (k : Type u) [Field k] (i : Fin 3) :
    rootDenominator k i ∈ polyGrading k (Fin 2) 1 := by
  fin_cases i
  · exact coord_mem k _
  · exact coord_mem k _
  · exact (polyGrading k (Fin 2) 1).add_mem (coord_mem k _) (coord_mem k _)

private theorem coefficientDenominator_mem (k : Type u) [Field k] (i : Fin 3) :
    coefficientChartDenominator k i ∈ polyGrading k (Fin 3) 1 := by
  fin_cases i
  · exact coord_mem k _
  · exact coord_mem k _
  · exact (polyGrading k (Fin 3) 1).add_mem
      ((polyGrading k (Fin 3) 1).add_mem (coord_mem k _) (coord_mem k _)) (coord_mem k _)

@[simp]
private theorem standardAffineTuple_zero (k : Type u) [Field k] (d : ℕ) :
    standardAffineTuple k d 0 = 1 := rfl

private theorem coefficientChart_eq (k : Type u) [Field k] (i : Fin 3) :
    coefficientChart k i = standardAffineChart k 2 ≫ (coefficientChartIso k i).hom := by
  unfold coefficientChart standardAffineChart coefficientChartIso
  symm
  refine affineTuple_map_graded_homogeneous k 2 2 _ _ _ _ _ _ ?_
    (coefficientChartDenominator k i) (coefficientDenominator_mem k i) ?_
  · apply MvPolynomial.ringHom_ext
    · intro c
      simp [linearGradedMap, tupleEval]
    · intro r
      change tupleEval k 2 (standardAffineTuple k 2)
        (MvPolynomial.aeval (coefficientChange k i false) (MvPolynomial.X r)) =
        tupleEval k 2 (coefficientChartTuple k i) (MvPolynomial.X r)
      rw [MvPolynomial.aeval_X]
      fin_cases i <;> fin_cases r <;>
        simp [tupleEval, coefficientChange, coefficientChartTuple, two_mul] <;> rfl
  · have h : tupleEval k 2 (coefficientChartTuple k i) (coefficientChartDenominator k i) = 1 := by
      fin_cases i <;> simp [tupleEval, coefficientChartDenominator, coefficientChartTuple] <;> ring
    rw [h]
    exact isUnit_one

private instance coefficientChart_open (k : Type u) [Field k] (i : Fin 3) :
    IsOpenImmersion (coefficientChart k i) := by
  rw [coefficientChart_eq]
  infer_instance

private theorem coefficientChart_range (k : Type u) [Field k] (i : Fin 3) :
    (coefficientChart k i).opensRange =
      Proj.basicOpen (polyGrading k (Fin 3)) (coefficientChartDenominator k i) := by
  have h : (standardAffineChart k 2 ≫ (coefficientChartIso k i).hom).opensRange =
      Proj.basicOpen (polyGrading k (Fin 3)) (coefficientChartDenominator k i) := by
    unfold coefficientChartIso
    apply changedChart_range
    change MvPolynomial.aeval (coefficientChange k i false) (coefficientChartDenominator k i) =
      MvPolynomial.X 0
    fin_cases i <;> simp [coefficientChange, coefficientChartDenominator] <;> ring
  have h' : Set.range (standardAffineChart k 2 ≫ (coefficientChartIso k i).hom) =
      (Proj.basicOpen (polyGrading k (Fin 3)) (coefficientChartDenominator k i)).carrier := congrArg (fun U => U.carrier) h
  apply SetLike.coe_injective
  exact (congrArg (fun f : Spec (.of (pairRing k)) ⟶ (projectiveSpace k 2).left =>
    Set.range f) (coefficientChart_eq k i)).trans h' 

private def coefficientOpenCover (k : Type u) [Field k] : (projectiveSpace k 2).left.OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 3)
    (fun _ => Spec (.of (pairRing k))) (coefficientChart k) (by
      intro x
      obtain ⟨i, hi⟩ := coefficientChart_covers k x
      rw [← coefficientChart_range] at hi
      exact ⟨i, hi⟩)

private def rootChartCoordinates (k : Type u) [Field k] (i : Fin 3) :
    Fin 2 → MvPolynomial (Fin 1) k :=
  fun r => tupleEval k 1 (standardAffineTuple k 1) (rootChange k i false r)

private theorem rootChartCoordinates_span (k : Type u) [Field k] (i : Fin 3) :
    Ideal.span (Set.range (rootChartCoordinates k i)) = ⊤ := by
  fin_cases i
  · exact affineTuple_span_of_unit (i := 0) (by simp [rootChartCoordinates, rootChange, tupleEval])
  · exact affineTuple_span_of_unit (i := 1) (by simp [rootChartCoordinates, rootChange, tupleEval])
  · let I := Ideal.span (Set.range (rootChartCoordinates k 2))
    have h0 : rootChartCoordinates k 2 0 ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have h1 : rootChartCoordinates k 2 1 ∈ I := Ideal.subset_span ⟨1, rfl⟩
    exact (Ideal.eq_top_iff_one I).2 (by
      simpa [rootChartCoordinates, rootChange, tupleEval] using I.add_mem h0 h1)

private theorem rootChart_eq (k : Type u) [Field k] (i : Fin 3) :
    rootChart k i = affineTuple k 1 (rootChartCoordinates k i) (rootChartCoordinates_span k i) := by
  unfold rootChart standardAffineChart rootChartIso
  refine affineTuple_map_graded_homogeneous k 1 1 _ _ _ _ _ _ ?_
    (rootDenominator k i) (rootDenominator_mem k i) ?_
  · apply MvPolynomial.ringHom_ext
    · intro c
      simp [linearGradedMap, tupleEval]
    · intro r
      change tupleEval k 1 (standardAffineTuple k 1)
        (MvPolynomial.aeval (rootChange k i false) (MvPolynomial.X r)) =
        tupleEval k 1 (rootChartCoordinates k i) (MvPolynomial.X r)
      simp [rootChartCoordinates, tupleEval]
  · have h : tupleEval k 1 (rootChartCoordinates k i) (rootDenominator k i) = 1 := by
      fin_cases i <;> simp [tupleEval, rootDenominator, rootChartCoordinates, rootChange]
    rw [h]
    exact isUnit_one

private theorem rootChart_over (k : Type u) [Field k] (i : Fin 3) :
    rootChart k i ≫ (projectiveSpace k 1).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) := by
  rw [rootChart_eq, affineTuple_over]

private theorem rootChart_eval (k : Type u) [Field k] (i : Fin 3) (t : pairRing k) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 => t)).toRingHom) ≫
      rootChart k i = affineTuple k 1 (rootChartTuple k i t) (rootChartTuple_span k i t) := by
  let a : MvPolynomial (Fin 1) k →ₐ[k] pairRing k := MvPolynomial.aeval (fun _ => t)
  have h : a ∘ rootChartCoordinates k i = rootChartTuple k i t := by
    funext r
    fin_cases i <;> fin_cases r <;>
      simp [rootChartCoordinates, tupleEval, rootChange, rootChartTuple, a, Function.comp_def,
        show standardAffineTuple k 1 (1 : Fin 2) = MvPolynomial.X 0 from rfl]
  have hs : Ideal.span (Set.range (a ∘ rootChartCoordinates k i)) = ⊤ :=
    h ▸ rootChartTuple_span k i t
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ rootChart k i = _
  rw [rootChart_eq, affineTuple_natural k a 1 _ _ hs]
  exact affineTuple_congr k 1 hs _ h

private def openProductMap {X Y Z U V : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : U ⟶ X) (b : V ⟶ Y) : pullback (a ≫ f) (b ≫ g) ⟶ pullback f g :=
  pullback.map _ _ _ _ a b (𝟙 _) (Category.comp_id _) (Category.comp_id _)

private theorem openProductMap_fst {X Y Z U V : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : U ⟶ X) (b : V ⟶ Y) :
    openProductMap f g a b ≫ pullback.fst f g = pullback.fst (a ≫ f) (b ≫ g) ≫ a := by
  exact pullback.lift_fst _ _ _

private theorem openProductMap_snd {X Y Z U V : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : U ⟶ X) (b : V ⟶ Y) :
    openProductMap f g a b ≫ pullback.snd f g = pullback.snd (a ≫ f) (b ≫ g) ≫ b := by
  exact pullback.lift_snd _ _ _

private instance openProductMap_open {X Y Z U V : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : U ⟶ X) (b : V ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b] :
    IsOpenImmersion (openProductMap f g a b) := by
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (show IsOpenImmersion a from inferInstance) (show IsOpenImmersion b from inferInstance) rfl rfl

private theorem openProductMap_range {X Y Z U V : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : U ⟶ X) (b : V ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b] :
    (openProductMap f g a b).opensRange =
      pullback.fst f g ⁻¹ᵁ a.opensRange ⊓ pullback.snd f g ⁻¹ᵁ b.opensRange := by
  let M := openProductMap f g a b
  let W := pullback.fst f g ⁻¹ᵁ a.opensRange ⊓ pullback.snd f g ⁻¹ᵁ b.opensRange
  change M.opensRange = W
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    constructor
    · refine ⟨pullback.fst (a ≫ f) (b ≫ g) y, ?_⟩
      exact congrArg (fun e : _ ⟶ X => e y) (openProductMap_fst f g a b).symm
    · refine ⟨pullback.snd (a ≫ f) (b ≫ g) y, ?_⟩
      exact congrArg (fun e : _ ⟶ Y => e y) (openProductMap_snd f g a b).symm
  · have hA : Set.range (W.ι ≫ pullback.fst f g) ⊆ Set.range a := by
      rintro x ⟨y, rfl⟩
      exact y.2.1
    have hB : Set.range (W.ι ≫ pullback.snd f g) ⊆ Set.range b := by
      rintro x ⟨y, rfl⟩
      exact y.2.2
    let A := IsOpenImmersion.lift a (W.ι ≫ pullback.fst f g) hA
    let B := IsOpenImmersion.lift b (W.ι ≫ pullback.snd f g) hB
    have hA' : A ≫ a = W.ι ≫ pullback.fst f g := IsOpenImmersion.lift_fac _ _ _
    have hB' : B ≫ b = W.ι ≫ pullback.snd f g := IsOpenImmersion.lift_fac _ _ _
    have h : A ≫ (a ≫ f) = B ≫ (b ≫ g) := by
      rw [← Category.assoc, ← Category.assoc, hA', hB', Category.assoc, Category.assoc,
        pullback.condition]
    have e : pullback.lift A B h ≫ M = W.ι := by
      apply pullback.hom_ext
      · rw [Category.assoc, openProductMap_fst, ← Category.assoc, pullback.lift_fst, hA']
      · rw [Category.assoc, openProductMap_snd, ← Category.assoc, pullback.lift_snd, hB']
    intro x hx
    exact ⟨pullback.lift A B h ⟨x, hx⟩, congrArg (fun m : W.toScheme ⟶ _ => m ⟨x, hx⟩) e⟩

private def rootTensorEquiv (k : Type u) [Field k] :
    MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k ≃ₐ[k] pairRing k :=
  (MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k).trans
    (MvPolynomial.renameEquiv k (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2))

private theorem rootTensorEquiv_left (k : Type u) [Field k] :
    (rootTensorEquiv k).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := MvPolynomial (Fin 1) k)
        (B := MvPolynomial (Fin 1) k)) =
      MvPolynomial.aeval (fun _ : Fin 1 => MvPolynomial.X 0) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [rootTensorEquiv, Algebra.TensorProduct.includeLeft_apply, MvPolynomial.renameEquiv_apply]
  rfl

private theorem rootTensorEquiv_right (k : Type u) [Field k] :
    (rootTensorEquiv k).toAlgHom.comp
      (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial (Fin 1) k)
        (B := MvPolynomial (Fin 1) k)) =
      MvPolynomial.aeval (fun _ : Fin 1 => MvPolynomial.X 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [rootTensorEquiv, Algebra.TensorProduct.includeRight_apply, MvPolynomial.renameEquiv_apply]
  rfl

private abbrev rootChartProduct (k : Type u) [Field k] (i : Fin 3) : Scheme.{u} :=
  pullback (rootChart k i ≫ (projectiveSpace k 1).hom)
    (rootChart k i ≫ (projectiveSpace k 1).hom)

private def rootChartProductMap (k : Type u) [Field k] (i : Fin 3) :
    rootChartProduct k i ⟶ linePair k :=
  openProductMap (projectiveSpace k 1).hom (projectiveSpace k 1).hom (rootChart k i) (rootChart k i)

private def rootChartProductIso (k : Type u) [Field k] (i : Fin 3) :
    Spec (.of (pairRing k)) ≅ rootChartProduct k i :=
  Scheme.Spec.mapIso (rootTensorEquiv k).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)).symm ≪≫
    pullback.congrHom (rootChart_over k i).symm (rootChart_over k i).symm

set_option maxHeartbeats 3500000 in
private theorem orderedChart_eq (k : Type u) [Field k] (i : Fin 3) :
    orderedChart k i = (rootChartProductIso k i).hom ≫ rootChartProductMap k i := by
  let a := rootChart k i ≫ (projectiveSpace k 1).hom
  let A := MvPolynomial (Fin 1) k
  let b := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let e := pullback.congrHom (rootChart_over k i).symm (rootChart_over k i).symm
  let T := Scheme.Spec.mapIso (rootTensorEquiv k).toRingEquiv.toCommRingCatIso.op
  let P := pullbackSpecIso k A A
  have he₀ : e.hom ≫ pullback.fst a a = pullback.fst b b := pullback.lift_fst _ _ _
  have he₁ : e.hom ≫ pullback.snd a a = pullback.snd b b := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change tuplePair k _ _ _ _ ≫ pullback.fst _ _ =
      ((T.hom ≫ P.inv ≫ e.hom) ≫ rootChartProductMap k i) ≫ pullback.fst _ _
    have hleft : tuplePair k (rootChartTuple k i (MvPolynomial.X 0))
        (rootChartTuple k i (MvPolynomial.X 1)) (rootChartTuple_span k i (MvPolynomial.X 0))
        (rootChartTuple_span k i (MvPolynomial.X 1)) ≫ pullback.fst
          (projectiveSpace k 1).hom (projectiveSpace k 1).hom =
      affineTuple k 1 (rootChartTuple k i (MvPolynomial.X 0))
        (rootChartTuple_span k i (MvPolynomial.X 0)) := pullback.lift_fst _ _ _
    rw [hleft]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    have hright : rootChartProductMap k i ≫ pullback.fst
        (projectiveSpace k 1).hom (projectiveSpace k 1).hom = pullback.fst a a ≫ rootChart k i :=
      openProductMap_fst _ _ _ _
    rw [hright]
    have hP : P.inv ≫ pullback.fst b b = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A)).toRingHom) :=
      pullbackSpecIso_inv_fst k A A
    simp only [Category.assoc, reassoc_of% he₀, reassoc_of% hP]
    have h : T.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A)).toRingHom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X 0 : pairRing k))).toRingHom) := by
      rw [show T.hom = Spec.map (CommRingCat.ofHom (rootTensorEquiv k).toRingHom) from rfl,
        ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (((rootTensorEquiv k).toAlgHom).comp
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A))).toRingHom) = _
      exact congrArg (fun m : A →ₐ[k] pairRing k => Spec.map (CommRingCat.ofHom m.toRingHom))
        (rootTensorEquiv_left k)
    exact (rootChart_eval k i (MvPolynomial.X 0)).symm.trans ((reassoc_of% h) (rootChart k i)).symm
  · change tuplePair k _ _ _ _ ≫ pullback.snd _ _ =
      ((T.hom ≫ P.inv ≫ e.hom) ≫ rootChartProductMap k i) ≫ pullback.snd _ _
    have hleft : tuplePair k (rootChartTuple k i (MvPolynomial.X 0))
        (rootChartTuple k i (MvPolynomial.X 1)) (rootChartTuple_span k i (MvPolynomial.X 0))
        (rootChartTuple_span k i (MvPolynomial.X 1)) ≫ pullback.snd
          (projectiveSpace k 1).hom (projectiveSpace k 1).hom =
      affineTuple k 1 (rootChartTuple k i (MvPolynomial.X 1))
        (rootChartTuple_span k i (MvPolynomial.X 1)) := pullback.lift_snd _ _ _
    rw [hleft]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    have hright : rootChartProductMap k i ≫ pullback.snd
        (projectiveSpace k 1).hom (projectiveSpace k 1).hom = pullback.snd a a ≫ rootChart k i :=
      openProductMap_snd _ _ _ _
    rw [hright]
    have hP : P.inv ≫ pullback.snd b b = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom) :=
      pullbackSpecIso_inv_snd k A A
    simp only [Category.assoc, reassoc_of% he₁, reassoc_of% hP]
    have h : T.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X 1 : pairRing k))).toRingHom) := by
      rw [show T.hom = Spec.map (CommRingCat.ofHom (rootTensorEquiv k).toRingHom) from rfl,
        ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (((rootTensorEquiv k).toAlgHom).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A))).toRingHom) = _
      exact congrArg (fun m : A →ₐ[k] pairRing k => Spec.map (CommRingCat.ofHom m.toRingHom))
        (rootTensorEquiv_right k)
    exact (rootChart_eval k i (MvPolynomial.X 1)).symm.trans ((reassoc_of% h) (rootChart k i)).symm

private instance orderedChart_open (k : Type u) [Field k] (i : Fin 3) :
    IsOpenImmersion (orderedChart k i) := by
  rw [orderedChart_eq]
  letI : IsOpenImmersion (rootChartProductMap k i) := openProductMap_open _ _ _ _
  exact IsOpenImmersion.comp _ _

private theorem orderedChart_range (k : Type u) [Field k] (i : Fin 3) :
    (orderedChart k i).opensRange =
      (pullback.fst _ _ : linePair k ⟶ _) ⁻¹ᵁ (rootChart k i).opensRange ⊓
      (pullback.snd _ _ : linePair k ⟶ _) ⁻¹ᵁ (rootChart k i).opensRange := by
  letI : IsOpenImmersion (rootChartProductMap k i) :=
    openProductMap_open _ _ _ _
  have h : ((rootChartProductIso k i).hom ≫ rootChartProductMap k i).opensRange =
      (rootChartProductMap k i).opensRange := Scheme.Hom.opensRange_comp_of_isIso _ _
  have h' : (rootChartProductMap k i).opensRange = _ := openProductMap_range _ _ _ _
  apply SetLike.coe_injective
  exact (congrArg (fun f : Spec (.of (pairRing k)) ⟶ linePair k => Set.range f)
    (orderedChart_eq k i)).trans (congrArg (fun U => U.carrier) (h.trans h'))

private theorem pairDenominator_eval (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : Fin 2 → R) (i : Fin 3) :
    tupleEval k 2 (pairCoefficients x y) (coefficientChartDenominator k i) =
      tupleEval k 1 x (rootDenominator k i) * tupleEval k 1 y (rootDenominator k i) := by
  fin_cases i <;> simp [tupleEval, pairCoefficients, coefficientChartDenominator, rootDenominator] <;> ring

private theorem tuples_cover_linePair (k : Type u) [Field k] (z : linePair k) :
    ∃ (R : Type u) (hR : CommRing R), letI := hR;
      ∃ (hAlg : Algebra k R), letI := hAlg;
      ∃ (x y : Fin 2 → R) (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
      (w : Spec (.of R)), tuplePair k x y hx hy w = z := by
  let U := linePairCover k
  let ij : Fin 2 × Fin 2 := U.idx z
  obtain ⟨w, hw⟩ := U.covers z
  letI := coordAlgebra k ij.1
  letI := coordAlgebra k ij.2
  let R := coordAway k ij.1 ⊗[k] coordAway k ij.2
  let e := pairChartIso k ij.1 ij.2
  let m := e.inv
  have hm : m ≫ U.f ij ≫ (linePairOver k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    have h := pairChartIso_over k ij.1 ij.2
    exact (congrArg (fun g => m ≫ g) h.symm).trans (e.inv_hom_id_assoc _)
  let P := pairChartPresentation k ij.1 ij.2 m hm
  let x := chartTuple k 1 ij.1 P.f
  let y := chartTuple k 1 ij.2 P.g
  have hx : Ideal.span (Set.range x) = ⊤ :=
    affineTuple_span_of_unit (i := ij.1) (by
      change IsUnit (chartTuple k 1 ij.1 P.f ij.1)
      exact (chartTuple_one k 1 ij.1 P.f).symm ▸ (isUnit_one : IsUnit (1 : R)))
  have hy : Ideal.span (Set.range y) = ⊤ :=
    affineTuple_span_of_unit (i := ij.2) (by
      change IsUnit (chartTuple k 1 ij.2 P.g ij.2)
      exact (chartTuple_one k 1 ij.2 P.g).symm ▸ (isUnit_one : IsUnit (1 : R)))
  have hl : m ≫ U.f ij = tuplePair k x y hx hy := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (P.left_eq.trans
        ((chartTuple_map k 1 ij.1 P.f P.hf).symm.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans (P.right_eq.trans
        ((chartTuple_map k 1 ij.2 P.g P.hg).symm.trans (pullback.lift_snd _ _ _).symm))
  refine ⟨R, inferInstance, inferInstance, x, y, hx, hy, e.hom w, ?_⟩
  change (e.hom ≫ tuplePair k x y hx hy) w = z
  exact (congrArg (fun f : U.X ij ⟶ linePair k => f w)
    ((congrArg (e.hom ≫ ·) hl.symm).trans (e.hom_inv_id_assoc (U.f ij)))).trans hw

set_option maxHeartbeats 1200000 in
private theorem orderedChart_preimage (k : Type u) [Field k] (i : Fin 3) :
    linePairQuotient k ⁻¹ᵁ (coefficientChart k i).opensRange = (orderedChart k i).opensRange := by
  rw [coefficientChart_range, orderedChart_range, rootChart_range]
  apply SetLike.ext
  intro z
  obtain ⟨R, hR, hAlg, x, y, hx, hy, w, rfl⟩ := tuples_cover_linePair k z
  letI := hR
  letI := hAlg
  let t := tuplePair k x y hx hy
  let U := Proj.basicOpen (polyGrading k (Fin 3)) (coefficientChartDenominator k i)
  let V := Proj.basicOpen (polyGrading k (Fin 2)) (rootDenominator k i)
  let L : linePair k ⟶ (projectiveSpace k 1).left := pullback.fst _ _
  let M : linePair k ⟶ (projectiveSpace k 1).left := pullback.snd _ _
  change w ∈ (t ≫ linePairQuotient k) ⁻¹ᵁ U ↔ w ∈ (t ≫ L) ⁻¹ᵁ V ⊓ (t ≫ M) ⁻¹ᵁ V
  have hf : t ≫ L = affineTuple k 1 x hx := pullback.lift_fst _ _ _
  have hg : t ≫ M = affineTuple k 1 y hy := pullback.lift_snd _ _ _
  rw [linePairQuotient_eval k x y hx hy (pairCoefficients_span_general x y hx hy), hf, hg]
  unfold U V
  rw [affineTuple_preimage_homogeneous k 2 _ _ Nat.zero_lt_one (coefficientDenominator_mem k i),
    affineTuple_preimage_homogeneous k 1 _ _ Nat.zero_lt_one (rootDenominator_mem k i),
    affineTuple_preimage_homogeneous k 1 _ _ Nat.zero_lt_one (rootDenominator_mem k i),
    pairDenominator_eval, PrimeSpectrum.basicOpen_mul]
  rfl

private theorem orderedChart_swap (k : Type u) [Field k] (i : Fin 3) :
    Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom) ≫ orderedChart k i =
      orderedChart k i ≫ linePairSwap k := by
  let x := rootChartTuple k i (MvPolynomial.X 0)
  let y := rootChartTuple k i (MvPolynomial.X 1)
  let hx := rootChartTuple_span k i (MvPolynomial.X 0)
  let hy := rootChartTuple_span k i (MvPolynomial.X 1)
  have ex : (swapOrdered k) ∘ x = y := by
    funext r
    fin_cases i <;> fin_cases r <;> simp [swapOrdered, x, y, rootChartTuple]
  have ey : (swapOrdered k) ∘ y = x := by
    funext r
    fin_cases i <;> fin_cases r <;> simp [swapOrdered, x, y, rootChartTuple]
  have hx' : Ideal.span (Set.range ((swapOrdered k) ∘ x)) = ⊤ := ex ▸ hy
  have hy' : Ideal.span (Set.range ((swapOrdered k) ∘ y)) = ⊤ := ey ▸ hx
  change Spec.map (CommRingCat.ofHom (swapOrdered k).toRingHom) ≫ tuplePair k x y hx hy =
    tuplePair k x y hx hy ≫ linePairSwap k
  rw [tuplePair_natural k (swapOrdered k) _ _ _ _ hx' hy', linePairSwap_tuple]
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ((affineTuple_congr k 1 hx' hy ex).trans
      (pullback.lift_fst _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans ((affineTuple_congr k 1 hy' hx ey).trans
      (pullback.lift_snd _ _ _).symm)

private theorem orderedChart_pullback (k : Type u) [Field k] (i : Fin 3) :
    IsPullback (orderedChart k i) (Spec.map (CommRingCat.ofHom (sumProduct k).toRingHom))
      (linePairQuotient k) (coefficientChart k i) :=
  (IsOpenImmersion.isPullback _ _ _ _ (orderedChart_quotient k i) (orderedChart_preimage k i)).flip

private theorem linePairQuotient_universal (k : Type u) [Field k]
    (T : Scheme.{u}) (f : linePair k ⟶ T) (hf : linePairSwap k ≫ f = f) :
    ∃! g : (projectiveSpace k 2).left ⟶ T, linePairQuotient k ≫ g = f := by
  let U := coefficientOpenCover k
  let e (i : Fin 3) := (orderedChart_pullback k i).isoPullback
  refine linePair_descend_of_local_squares k U e (fun _ => Iso.refl _) ?_ ?_ f hf
  · intro i
    let j : Fin 3 := i
    exact ((orderedChart_pullback k j).isoPullback_hom_snd).trans (Category.comp_id _).symm
  · intro i
    let j : Fin 3 := i
    have h := (orderedChart_pullback k j).isoPullback_hom_fst
    exact (congrArg (_ ≫ ·) h).trans ((orderedChart_swap k j).trans
      ((congrArg (· ≫ linePairSwap k) h.symm).trans (Category.assoc _ _ _)))

section

open scoped Polynomial

private def comparisonNat (k : Type u) [Field k]
    (s : (PowerSeries k)[X] →ₐ[k] branchRing k)
    (stage : ∀ n, (seriesQuotient k n)[X] →+* bivariateStage k n)
    (hs : ∀ n, (stage n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp s.toRingHom)) :
    bivariateAdicDiagram k ⟶ directionalDiagram k where
  app n := relativeLinePolynomialPoint k (directionalComparison k s stage hs n)
  naturality m n a := by
    let f := (Ideal.Quotient.factorPow (MvPolynomial.idealOfVars (Option Unit) k)
      (Nat.succ_le_succ a.le))
    let F : bivariateStage k n →ₐ[k] bivariateStage k m := ⟨f, fun _ => rfl⟩
    change Spec.map (CommRingCat.ofHom F.toRingHom) ≫ relativeLinePolynomialPoint k _ =
      relativeLinePolynomialPoint k _ ≫ relativeLineMap k (seriesChange k a.le)
    rw [relativeLinePolynomialPoint_comp, relativeLinePolynomialPoint_changeBase]
    apply congrArg (relativeLinePolynomialPoint k)
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (bivariateStage_natural k s.toRingHom stage hs a.le) x

private def leftComparison (k : Type u) [Field k] :=
  comparisonNat k (orderedFirstAlg k) (bivariateFirstStage k) (bivariateFirstStage_factor k)

private def rightComparison (k : Type u) [Field k] :=
  comparisonNat k (orderedSecondAlg k) (bivariateSecondStage k) (bivariateSecondStage_factor k)

private def leftBranch (k : Type u) [Field k] :=
  relativeLinePolynomialPoint k (A := PowerSeries k) (R := branchRing k) (orderedFirstAlg k)

private def rightBranch (k : Type u) [Field k] :=
  relativeLinePolynomialPoint k (A := PowerSeries k) (R := branchRing k) (orderedSecondAlg k)

private def directionalQuotient (k : Type u) [Field k] :
    (directionalCocone k).pt ⟶ (projectiveSpace k 2).left :=
  directionalPair k (PowerSeries.X : PowerSeries k) ≫ linePairQuotient k

private def directionalQuotientLegs (k : Type u) [Field k] :
    directionalDiagram k ⟶ (Functor.const ℕ).obj (projectiveSpace k 2).left :=
  directionalPairLegs k ≫ (Functor.const ℕ).map (linePairQuotient k)

private theorem directionalQuotientLegs_fac (k : Type u) [Field k] (n : ℕ) :
    (directionalCocone k).ι.app n ≫ directionalQuotient k = (directionalQuotientLegs k).app n := by
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ linePairQuotient k) (directionalPairLegs_comp k n))

private theorem relativeLinePolynomialPoint_pair (k : Type u) [Field k] {A R : Type u}
    [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (f : A[X] →ₐ[k] R) (t : A) :
    relativeLinePolynomialPoint k f ≫ directionalPair k t =
      tuplePair k (![1, f Polynomial.X] : Fin 2 → R)
        (![1, f (Polynomial.C t)] : Fin 2 → R)
        (affineTuple_span_of_unit (i := 0) isUnit_one)
        (affineTuple_span_of_unit (i := 0) isUnit_one) := by
  let a := f.comp (IsScalarTower.toAlgHom k A A[X])
  apply pullback.hom_ext
  · change (_ ≫ directionalPair k t) ≫ pullback.fst _ _ = _
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
  · change (_ ≫ directionalPair k t) ≫ pullback.snd _ _ = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    rw [← Category.assoc]
    have h : relativeLinePolynomialPoint k f ≫
        (pullback.snd _ _ : relativeLine k A ⟶ Spec (.of A)) =
        Spec.map (CommRingCat.ofHom a.toRingHom) := pullback.lift_snd _ _ _
    rw [h, algebraicPoint_natural]
    exact (pullback.lift_snd _ _ _).symm

private theorem branchQuotient_left (k : Type u) [Field k] :
    leftBranch k ≫ directionalQuotient k = branchTupleMap k := by
  let s : branchRing k := (PowerSeries.X : PowerSeries k) ⊗ₜ[k] (1 : PowerSeries k)
  let t : branchRing k := (1 : PowerSeries k) ⊗ₜ[k] (PowerSeries.X : PowerSeries k)
  change (relativeLinePolynomialPoint k (A := PowerSeries k) (R := branchRing k) (orderedFirstAlg k)) ≫ directionalPair k PowerSeries.X ≫ _ = _
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [relativeLinePolynomialPoint_pair]
  have hs : orderedFirstAlg k Polynomial.X = s := by
    change orderedFirst k Polynomial.X = _
    simp [orderedFirst, s]
  have ht : orderedFirstAlg k (Polynomial.C PowerSeries.X) = t := by
    change orderedFirst k (Polynomial.C PowerSeries.X) = _
    simp [orderedFirst, t, Algebra.TensorProduct.includeRight_apply]
  refine (linePairQuotient_eval k _ _
    (affineTuple_span_of_unit (i := 0) isUnit_one)
    (affineTuple_span_of_unit (i := 0) isUnit_one)
    (pairCoefficients_span_general _ _ (affineTuple_span_of_unit (i := 0) isUnit_one)
      (affineTuple_span_of_unit (i := 0) isUnit_one))).trans ?_
  apply affineTuple_congr
  funext i
  fin_cases i <;> simp [pairCoefficients, branchTuple, hs, ht, s, t, add_comm, mul_comm]

private theorem branchQuotient_right (k : Type u) [Field k] :
    rightBranch k ≫ directionalQuotient k = branchTupleMap k := by
  let s : branchRing k := (PowerSeries.X : PowerSeries k) ⊗ₜ[k] (1 : PowerSeries k)
  let t : branchRing k := (1 : PowerSeries k) ⊗ₜ[k] (PowerSeries.X : PowerSeries k)
  change (relativeLinePolynomialPoint k (A := PowerSeries k) (R := branchRing k) (orderedSecondAlg k)) ≫ directionalPair k PowerSeries.X ≫ _ = _
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [relativeLinePolynomialPoint_pair]
  have hs : orderedSecondAlg k (Polynomial.C PowerSeries.X) = s := by
    change orderedSecond k (Polynomial.C PowerSeries.X) = _
    simp [orderedSecond, s]
  have ht : orderedSecondAlg k Polynomial.X = t := by
    change orderedSecond k Polynomial.X = _
    simp [orderedSecond, t]
  refine (linePairQuotient_eval k _ _
    (affineTuple_span_of_unit (i := 0) isUnit_one)
    (affineTuple_span_of_unit (i := 0) isUnit_one)
    (pairCoefficients_span_general _ _ (affineTuple_span_of_unit (i := 0) isUnit_one)
      (affineTuple_span_of_unit (i := 0) isUnit_one))).trans ?_
  apply affineTuple_congr
  funext i
  fin_cases i <;> simp [pairCoefficients, branchTuple, hs, ht, s, t, add_comm, mul_comm]

private theorem relativeLineMap_pullback (k : Type u) [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) :
    IsPullback (relativeLineMap k f)
      (pullback.snd (projectiveSpace k 1).hom (Spec.map (CommRingCat.ofHom (algebraMap k B))))
      (pullback.snd (projectiveSpace k 1).hom (Spec.map (CommRingCat.ofHom (algebraMap k A))))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  let c := (projectiveSpace k 1).hom
  let a := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let b := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let g := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hb : g ≫ a = b := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)
  have hf : relativeLineMap k f ≫ pullback.fst c a = pullback.fst c b :=
    pullback.lift_fst _ _ _
  have hs : relativeLineMap k f ≫ pullback.snd c a = pullback.snd c b ≫ g :=
    pullback.lift_snd _ _ _
  exact IsPullback.of_right (hf.symm ▸ hb.symm ▸ IsPullback.of_hasPullback c b) hs
    (IsPullback.of_hasPullback c a)

private theorem relativeLineMap_closed (k : Type u) [Field k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Surjective f) : IsClosedImmersion (relativeLineMap k f) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
    (relativeLineMap_pullback k f).flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom f.toRingHom) hf)

private theorem seriesChange_surjective (k : Type u) [Field k] {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (seriesChange k h) := by
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ y, rfl⟩

private theorem seriesChangeZero_ker (k : Type u) [Field k] (n : ℕ) :
    RingHom.ker (seriesChange k (Nat.zero_le n)).toRingHom =
      Ideal.span {seriesReduce k n PowerSeries.X} := by
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n)) :
      seriesIdeal k ^ (n + 1) ≤ seriesIdeal k ^ (0 + 1))) = _
  rw [Ideal.Quotient.factor_ker, pow_one]
  change Ideal.map (Ideal.Quotient.mk _) (Ideal.span {PowerSeries.X}) = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private theorem idealOfGlobalSections_appTop_zero {X : Scheme.{u}} (I : Ideal Γ(X, ⊤))
    {x : Γ(X, ⊤)} (hx : x ∈ I) :
    ((Scheme.IdealSheafData.ofIdealTop I).subschemeι.appTop).hom x = 0 := by
  let J := Scheme.IdealSheafData.ofIdealTop I
  let i := J.subschemeι
  change (i.appTop).hom x = 0
  apply J.subscheme.IsSheaf.section_ext
  intro z hz
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := ⊤) (x := i z) (by simp)
  refine ⟨i ⁻¹ᵁ U, le_top, hzU, ?_⟩
  let r := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  have e : r ≫ i.app U = i.appTop ≫
      J.subscheme.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op :=
    i.naturality (homOfLE le_top).op
  have hh : r.hom x ∈ J.ideal ⟨U, hU⟩ := by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ hx
  have hker : r.hom x ∈ i.ker.ideal ⟨U, hU⟩ := J.ker_subschemeι.symm ▸ hh
  have hz := RingHom.mem_ker.mp (i.ideal_ker_le _ hker)
  rw [map_zero, ← CommRingCat.comp_apply, ← e, CommRingCat.comp_apply]
  exact hz

private theorem nilpotent_ker_fst {X Y Z : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) [QuasiCompact f]
    (e : Z ⟶ Y) [IsClosedImmersion e] (n : ℕ) (he : e.ker ^ n = ⊥) :
    (pullback.fst f e).ker ^ n = ⊥ := by
  let I := RingHom.ker e.appTop.hom
  let K := Ideal.map f.appTop.hom I
  let J := Scheme.IdealSheafData.ofIdealTop K
  have hJ : e.ker.comap f ≤ J := by
    apply (Scheme.IdealSheafData.le_map_iff_comap_le (I := J) (f := f)).mp
    apply Scheme.IdealSheafData.le_of_isAffine
    rw [e.ker_apply, Scheme.IdealSheafData.map, (J.subschemeι ≫ f).ker_apply]
    intro x hx
    change ((J.subschemeι ≫ f).appTop).hom x = 0
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact idealOfGlobalSections_appTop_zero K (Ideal.mem_map_of_mem _ hx)
  have hI : I ^ n = ⊥ := by
    have h := congrArg (fun x : Y.IdealSheafData => x.ideal ⟨⊤, isAffineOpen_top Y⟩) he
    rw [Scheme.IdealSheafData.ideal_pow] at h
    change (e.ker.ideal ⟨⊤, isAffineOpen_top Y⟩) ^ n = _ at h
    rw [e.ker_apply, Scheme.IdealSheafData.ideal_bot] at h
    exact h
  have hK : K ^ n = ⊥ := by
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have hJn : J ^ n = ⊥ := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.ideal_pow]
    change (J.ideal U) ^ n = _
    rw [show J = Scheme.IdealSheafData.ofIdealTop K from rfl, Scheme.IdealSheafData.ofIdealTop_ideal,
      ← Ideal.map_pow, hK, Ideal.map_bot]
    simp
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact le_antisymm ((pow_le_pow_left' hJ n).trans_eq hJn) bot_le

private theorem specMap_ker_appTop {A B : CommRingCat.{u}} (p : A ⟶ B) :
    RingHom.ker (Spec.map p).appTop.hom =
      (RingHom.ker p.hom).comap (Scheme.ΓSpecIso A).hom.hom := by
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv,
    RingHom.comap_ker, RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality]

private theorem directionalStage_closed (k : Type u) [Field k] (n : ℕ) :
    IsClosedImmersion ((directionalDiagram k).map (homOfLE (Nat.zero_le n))) :=
  relativeLineMap_closed k _ (seriesChange_surjective k _)

private theorem directionalStage_kernel (k : Type u) [Field k] (n : ℕ) :
    ((directionalDiagram k).map (homOfLE (Nat.zero_le n))).ker ^ (n + 1) = ⊥ := by
  with_unfolding_all
    let f := seriesChange k (Nat.zero_le n)
    let p := CommRingCat.ofHom f.toRingHom
    let e := Spec.map p
    letI : IsClosedImmersion e := IsClosedImmersion.spec_of_surjective p (seriesChange_surjective k (Nat.zero_le n))
    let t := (pullback.snd _ _ : relativeLine k (seriesQuotient k n) ⟶ Spec (.of (seriesQuotient k n)))
    letI : QuasiCompact t := by
      letI : IsProper (projectiveSpace k 1).hom := projectiveSpace_proper k 1
      exact inferInstanceAs (QuasiCompact (pullback.snd (projectiveSpace k 1).hom
        (Spec.map (CommRingCat.ofHom (algebraMap k (seriesQuotient k n))))))
    have h : (RingHom.ker p.hom) ^ (n + 1) = ⊥ := by
      change (RingHom.ker f.toRingHom) ^ (n + 1) = ⊥
      rw [seriesChangeZero_ker, Ideal.span_singleton_pow, seriesReduce_X_nilpotent, Ideal.span_singleton_zero]
    have he : e.ker ^ (n + 1) = ⊥ := by
      apply Scheme.IdealSheafData.ext_of_isAffine
      rw [Scheme.IdealSheafData.ideal_pow]
      change (e.ker.ideal ⟨⊤, isAffineOpen_top _⟩) ^ (n + 1) = _
      rw [e.ker_apply]
      change (RingHom.ker e.appTop.hom) ^ (n + 1) = ⊥
      rw [specMap_ker_appTop p]
      exact le_antisymm ((Ideal.le_comap_pow (K := RingHom.ker p.hom) (Scheme.ΓSpecIso _).hom.hom (n + 1)).trans (by
        rw [h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1])) bot_le
    have heq : (relativeLineMap k f).ker = (pullback.fst t e).ker := by
      let hP : IsPullback (relativeLineMap k f) (pullback.snd
        (projectiveSpace k 1).hom (Spec.map (CommRingCat.ofHom (algebraMap k (seriesQuotient k 0)))))
        t e := relativeLineMap_pullback k f
      exact (congrArg Scheme.Hom.ker hP.isoPullback_hom_fst.symm).trans
        (Scheme.Hom.ker_comp_of_isIso hP.isoPullback.hom _)
    change (relativeLineMap k f).ker ^ (n + 1) = ⊥
    rw [heq]
    exact nilpotent_ker_fst t e _ he

private theorem directionalQuotientLegs_quasiCompact (k : Type u) [Field k] (n : ℕ) :
    QuasiCompact ((directionalQuotientLegs k).app n) := by
  with_unfolding_all
    let t := (pullback.snd _ _ : relativeLine k (seriesQuotient k n) ⟶ Spec (.of (seriesQuotient k n)))
    letI : IsProper (projectiveSpace k 1).hom := projectiveSpace_proper k 1
    letI : IsProper (projectiveSpace k 2).hom := projectiveSpace_proper k 2
    letI : QuasiCompact t := inferInstanceAs (QuasiCompact (pullback.snd (projectiveSpace k 1).hom
        (Spec.map (CommRingCat.ofHom (algebraMap k (seriesQuotient k n))))))
    letI : CompactSpace (relativeLine k (seriesQuotient k n)) := QuasiCompact.compactSpace_of_compactSpace t
    letI : CompactSpace ((directionalDiagram k).obj n) := inferInstanceAs (CompactSpace (relativeLine k (seriesQuotient k n)))
    exact QuasiCompact.of_comp ((directionalQuotientLegs k).app n) (projectiveSpace k 2).hom

private theorem directionalQuotient_zero (k : Type u) [Field k] :
    (directionalQuotientLegs k).app 0 = (directionalZeroIso k).hom ≫ projectiveLineInPlane k := by
  with_unfolding_all
    have hzero : seriesReduce k 0 PowerSeries.X = 0 := by
      simpa using seriesReduce_X_nilpotent k 0
    have hpair : (directionalPairLegs k).app 0 =
        (directionalZeroIso k).hom ≫ appendZeroOnLine k := by
      change directionalPair k (seriesReduce k 0 PowerSeries.X) =
        (directionalZeroIso k).hom ≫ appendZeroOnLine k
      rw [hzero]
      let c := (projectiveSpace k 1).hom
      let a := Spec.map (CommRingCat.ofHom (algebraMap k (seriesQuotient k 0)))
      let e := (directionalZeroIso k).hom
      have hp : e = pullback.fst c a := by
        change relativeLineMap k (seriesQuotientZero k).symm.toAlgHom ≫ pullback.fst _ _ = _
        exact pullback.lift_fst _ _ _
      let b := appendZeroOnLine k
      have hb₁ : b ≫ pullback.fst c c = 𝟙 _ := pullback.lift_fst _ _ _
      have hb₂ : b ≫ pullback.snd c c = c ≫ (projectiveLine_zero k).left := pullback.lift_snd _ _ _
      have hd₁ : directionalPair k (0 : seriesQuotient k 0) ≫ pullback.fst c c =
          pullback.fst c a := pullback.lift_fst _ _ _
      have hd₂ : directionalPair k (0 : seriesQuotient k 0) ≫ pullback.snd c c =
          pullback.snd c a ≫ algebraicPoint k (0 : seriesQuotient k 0) := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · change directionalPair k (0 : seriesQuotient k 0) ≫ pullback.fst c c =
          (e ≫ b) ≫ pullback.fst c c
        exact hd₁.trans (hp.symm.trans ((Category.comp_id e).symm.trans
          ((congrArg (e ≫ ·) hb₁.symm).trans (Category.assoc e b (pullback.fst c c)).symm)))
      · change directionalPair k (0 : seriesQuotient k 0) ≫ pullback.snd c c =
          (e ≫ b) ≫ pullback.snd c c
        have ha := algebraicPoint_natural k (0 : k) (Algebra.ofId k (seriesQuotient k 0))
        rw [map_zero] at ha
        have hq : pullback.fst c a ≫ c = pullback.snd c a ≫ a := pullback.condition
        have heq : pullback.snd c a ≫ algebraicPoint k (0 : seriesQuotient k 0) =
            e ≫ c ≫ (projectiveLine_zero k).left :=
          (congrArg (pullback.snd c a ≫ ·) ha.symm).trans
            ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ algebraicPoint k (0 : k)) hq.symm).trans
            ((Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) hp.symm
              (congrArg (c ≫ ·) (projectiveLine_zero_tuple k).symm)))))
        exact hd₂.trans (heq.trans ((congrArg (e ≫ ·) hb₂.symm).trans
          (Category.assoc e b (pullback.snd c c)).symm))
    change (directionalPairLegs k).app 0 ≫ linePairQuotient k = _
    rw [hpair, Category.assoc, append_zero_quotient]

private def closedEvaluationAlg (k : Type u) [Field k] (a : k) :
    (PowerSeries k)[X] →ₐ[k] k where
  toRingHom := closedEvaluation k a
  commutes' c := by
    rw [IsScalarTower.algebraMap_eq k (PowerSeries k) (PowerSeries k)[X]]
    change (closedEvaluation k a) (Polynomial.C (algebraMap k (PowerSeries k) c)) = c
    simp [closedEvaluation, PowerSeries.algebraMap_apply]

private theorem algebraicPoint_closedPoint (k : Type u) [Field k] (a : k) :
    algebraicPoint k a (⊥ : PrimeSpectrum k) = projectiveLinePoint k a := by
  with_unfolding_all
    apply (projectiveLine_root_complement k a _).mp
    change (⊥ : PrimeSpectrum k) ∉ algebraicPoint k a ⁻¹ᵁ Proj.basicOpen _ (linearRoot k a)
    unfold algebraicPoint
    rw [affineTuple_preimage_homogeneous k 1 _ _ Nat.zero_lt_one (linearRoot_homogeneous k a)]
    simp [tupleEval, linearRoot]
    exact Set.notMem_empty _

private theorem closedEvaluation_closedPoint (k : Type u) [Field k] (a : k) :
    relativeLinePolynomialPoint k (closedEvaluationAlg k a) (⊥ : PrimeSpectrum k) =
      (directionalCocone k).ι.app 0 ((directionalZeroIso k).inv (projectiveLinePoint k a)) := by
  let p : Spec (.of k) ⟶ (directionalDiagram k).obj 0 :=
    relativeLinePoint k a (seriesQuotientZero k).toAlgHom
  have hp : p ≫ (directionalZeroIso k).hom = algebraicPoint k a := by
    change relativeLinePoint k a (seriesQuotientZero k).toAlgHom ≫
      relativeLineMap k (seriesQuotientZero k).symm.toAlgHom ≫ pullback.fst _ _ = _
    rw [← Category.assoc, relativeLinePoint_changeBase]
    exact pullback.lift_fst _ _ _
  have hpinv : p = algebraicPoint k a ≫ (directionalZeroIso k).inv := by
    symm
    calc
      _ = (p ≫ (directionalZeroIso k).hom) ≫ (directionalZeroIso k).inv :=
        congrArg (· ≫ (directionalZeroIso k).inv) hp.symm
      _ = p := by rw [Category.assoc, (directionalZeroIso k).hom_inv_id, Category.comp_id]
  have hα : closedEvaluationAlg k a Polynomial.X = a := by
    change closedEvaluation k a Polynomial.X = _
    simp [closedEvaluation]
  have hβ : (closedEvaluationAlg k a).comp (IsScalarTower.toAlgHom k (PowerSeries k) (PowerSeries k)[X]) =
       (seriesQuotientZero k).toAlgHom.comp (seriesReduce k 0) := by
    ext x
    change closedEvaluation k a (Polynomial.C x) = (seriesQuotientZero k) (seriesReduce k 0 x)
    change Polynomial.eval₂ PowerSeries.constantCoeff a (Polynomial.C x) = _
    rw [Polynomial.eval₂_C]
    rfl
  have hpl : p ≫ (directionalCocone k).ι.app 0 = relativeLinePolynomialPoint k (closedEvaluationAlg k a) := by
    change relativeLinePoint k a (seriesQuotientZero k).toAlgHom ≫ relativeLineMap k (seriesReduce k 0) = _
    rw [relativeLinePoint_changeBase, relativeLinePolynomialPoint, hα, hβ]
  rw [← hpl, hpinv]
  change (directionalCocone k).ι.app 0 ((directionalZeroIso k).inv (algebraicPoint k a (⊥ : PrimeSpectrum k))) = _
  rw [algebraicPoint_closedPoint]

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial

abbrev psIdeal (R : Type u) [CommRing R] : Ideal (PowerSeries R) :=
  Ideal.span {PowerSeries.X}

abbrev psStage (R : Type u) [CommRing R] (n : ℕ) := PowerSeries R ⧸ psIdeal R ^ (n + 1)

abbrev psDiagram (R : Type u) [CommRing R] : ℕ ⥤ CommRingCat.{u}ᵒᵖ :=
  positiveStages ⋙ adicDiagram (psIdeal R)

abbrev psRingCocone (R : Type u) [CommRing R] : Cocone (psDiagram R) :=
  Cocone.mk (Opposite.op (.of (PowerSeries R))) {
    app n := (CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal R ^ (n + 1)))).op
    naturality i j h := by
      apply Quiver.Hom.unop_inj
      ext a
      rfl }

abbrev psCocone (R : Type u) [CommRing R] : Cocone (psDiagram R ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCocone (psRingCocone R)

theorem psStage_mk_eq {R : Type u} [CommRing R] (n : ℕ) (p q : PowerSeries R) :
    Ideal.Quotient.mk (psIdeal R ^ (n + 1)) p = Ideal.Quotient.mk _ q ↔
      ∀ i ≤ n, PowerSeries.coeff i p = PowerSeries.coeff i q := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Nat.lt_succ_iff]

def psStageCoeff {R : Type u} [CommRing R] (n i : ℕ) (hi : i ≤ n) (q : psStage R n) : R :=
  Quotient.liftOn' q (PowerSeries.coeff i) fun p q h => (psStage_mk_eq n p q).mp
    (Quotient.sound h) i hi

@[simp]
theorem psStageCoeff_mk {R : Type u} [CommRing R] (n i : ℕ) (hi : i ≤ n) (p : PowerSeries R) :
    psStageCoeff n i hi (Ideal.Quotient.mk _ p) = PowerSeries.coeff i p := rfl

theorem ps_stage_eq {R : Type u} [CommRing R] (n : ℕ) (p q : psStage R n)
    (h : ∀ i (hi : i ≤ n), psStageCoeff n i hi p = psStageCoeff n i hi q) : p = q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (psStage_mk_eq n p q).mpr h

theorem psStageCoeff_change {R : Type u} [CommRing R] {m n : ℕ} (h : m ≤ n)
    (i : ℕ) (hi : i ≤ m) (p : psStage R n) :
    psStageCoeff m i hi (Ideal.Quotient.factorPow (psIdeal R) (Nat.succ_le_succ h) p) =
      psStageCoeff n i (hi.trans h) p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rfl

def psRingIsColimit (R : Type u) [CommRing R] : IsColimit (psRingCocone R) := by
  apply IsColimit.ofExistsUnique
  intro s
  let f (n : ℕ) : s.pt.unop →+* psStage R n := (s.ι.app n).unop.hom
  have hf {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorPow (psIdeal R) (Nat.succ_le_succ hle)).comp (f n) = f m :=
    congrArg (fun e : (psDiagram R).obj m ⟶ s.pt => (Quiver.Hom.unop e).hom)
      (s.w (homOfLE hle))
  let g (x : s.pt.unop) := PowerSeries.mk fun i => psStageCoeff i i le_rfl (f i x)
  have hg (n : ℕ) (x : s.pt.unop) : Ideal.Quotient.mk (psIdeal R ^ (n + 1)) (g x) = f n x := by
    apply ps_stage_eq
    intro i hi
    rw [psStageCoeff_mk, PowerSeries.coeff_mk]
    change psStageCoeff i i le_rfl (f i x) = _
    exact (congrArg (psStageCoeff i i le_rfl) (DFunLike.congr_fun (hf hi) x).symm).trans
      (psStageCoeff_change hi i le_rfl _)
  have hg_ext (p q : PowerSeries R) (h : ∀ n,
      Ideal.Quotient.mk (psIdeal R ^ (n + 1)) p = Ideal.Quotient.mk _ q) : p = q := by
    ext i
    exact (psStage_mk_eq i p q).mp (h i) i le_rfl
  let G : s.pt.unop →+* PowerSeries R := {
    toFun := g
    map_one' := hg_ext _ _ (fun n => by rw [hg, map_one, map_one])
    map_mul' x y := hg_ext _ _ (fun n => by simp only [map_mul, hg])
    map_zero' := hg_ext _ _ (fun n => by rw [hg, map_zero, map_zero])
    map_add' x y := hg_ext _ _ (fun n => by simp only [map_add, hg]) }
  refine ⟨(CommRingCat.ofHom G).op, ?_, ?_⟩
  · intro n
    apply Quiver.Hom.unop_inj
    ext x
    exact hg n x
  · intro e he
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply hg_ext
    intro n
    change Ideal.Quotient.mk (psIdeal R ^ (n + 1)) (e.unop.hom x) =
      Ideal.Quotient.mk (psIdeal R ^ (n + 1)) (g x)
    rw [hg]
    exact congrArg (fun v : (psDiagram R).obj n ⟶ s.pt => Quiver.Hom.unop v x)
      (he n)

theorem psStage_change_surj {R : Type u} [CommRing R] {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (Ideal.Quotient.factorPow (psIdeal R) (Nat.succ_le_succ h)) := by
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ y, rfl⟩

def psIsColimit (R : Type u) [CommRing R] [IsLocalRing R] : IsColimit (psCocone R) := by
  let J := psIdeal R
  have hproper (n : ℕ) : J ^ (n + 1) ≠ ⊤ := by
    change Ideal.span {PowerSeries.X} ^ (n + 1) ≠ ⊤
    rw [Ideal.span_singleton_pow]
    intro h
    have hu := (Ideal.span_singleton_eq_top.mp h).map (PowerSeries.constantCoeff (R := R))
    simpa using hu
  letI (n : ℕ) : Nontrivial (psStage R n) := Ideal.Quotient.nontrivial_iff.mpr (hproper n)
  letI (n : ℕ) : IsLocalRing (psStage R n) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  letI (n : ℕ) : IsLocalRing ↑((psDiagram R).obj n).unop :=
    inferInstanceAs (IsLocalRing (psStage R n))
  let a : PrimeSpectrum (psStage R 0) := IsLocalRing.closedPoint _
  have ha : (psCocone R).ι.app 0 a = IsLocalRing.closedPoint (PowerSeries R) := by
    change PrimeSpectrum.comap (Ideal.Quotient.mk (J ^ (0 + 1))) a = _
    letI := IsLocalHom.of_surjective (Ideal.Quotient.mk (J ^ (0 + 1))) Ideal.Quotient.mk_surjective
    exact IsLocalRing.comap_closedPoint _
  refine localSpecColimit (psRingIsColimit R) a (fun x => ?_) ?_
  · change (x : PrimeSpectrum (PowerSeries R)) ⤳ (psCocone R).ι.app 0 a
    rw [ha]
    exact IsLocalRing.specializes_closedPoint (x : PrimeSpectrum (PowerSeries R))
  · intro n x
    have he : (psDiagram R ⋙ Scheme.Spec).map (homOfLE (Nat.zero_le n)) a =
        IsLocalRing.closedPoint (psStage R n) := by
      change PrimeSpectrum.comap (Ideal.Quotient.factorPow J (Nat.succ_le_succ (Nat.zero_le n))) a = _
      letI := IsLocalHom.of_surjective _ (psStage_change_surj (R := R) (Nat.zero_le n))
      exact IsLocalRing.comap_closedPoint _
    exact he ▸ IsLocalRing.specializes_closedPoint (x : PrimeSpectrum (psStage R n))

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial TensorProduct

theorem dirLeg_closed (k : Type u) [Field k] (n : ℕ) :
    IsClosedImmersion ((directionalCocone k).ι.app n) :=
  relativeLineMap_closed k (seriesReduce k n) Ideal.Quotient.mk_surjective

abbrev lineBase (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :
    relativeLine k A ⟶ Spec (.of A) := pullback.snd _ _

/- A compatible map of diagrams lets a cocone on the directional stages
be evaluated on the spectrum of a complete local ring. We will do this
both at the generic point and at the closed points of the special line. -/
structure DirProbe (k : Type u) [Field k] {H : ℕ ⥤ Scheme.{u}} (c : Cocone H) where
  hom : c.pt ⟶ (directionalCocone k).pt
  stage (n : ℕ) : H.obj n ⟶ (directionalDiagram k).obj n
  fac (n : ℕ) : stage n ≫ (directionalCocone k).ι.app n = c.ι.app n ≫ hom

def dirProbe_of_base (k : Type u) [Field k] {H : ℕ ⥤ Scheme.{u}} (c : Cocone H)
    (q : c.pt ⟶ (directionalCocone k).pt)
    (b : ∀ n, H.obj n ⟶ Spec (.of (seriesQuotient k n)))
    (hb : ∀ n, c.ι.app n ≫ q ≫ lineBase k (PowerSeries k) =
      b n ≫ Spec.map (CommRingCat.ofHom (seriesReduce k n).toRingHom)) :
    DirProbe k c where
  hom := q
  stage n := (relativeLineMap_pullback k (seriesReduce k n)).lift (c.ι.app n ≫ q) (b n)
    ((Category.assoc _ _ _).trans (hb n))
  fac n := (relativeLineMap_pullback k (seriesReduce k n)).lift_fst _ _ _

def DirProbe.toNatTrans {k : Type u} [Field k] {H : ℕ ⥤ Scheme.{u}} {c : Cocone H}
    (p : DirProbe k c) : H ⟶ directionalDiagram k where
  app := p.stage
  naturality i j e := by
    letI : IsClosedImmersion ((directionalCocone k).ι.app j) := dirLeg_closed k j
    apply (cancel_mono ((directionalCocone k).ι.app j)).mp
    rw [Category.assoc, p.fac, Category.assoc, (directionalCocone k).w, p.fac,
      ← Category.assoc, c.w]

def DirProbe.desc {k : Type u} [Field k] {H : ℕ ⥤ Scheme.{u}} {c : Cocone H}
    (p : DirProbe k c) (hc : IsColimit c) (s : Cocone (directionalDiagram k)) : c.pt ⟶ s.pt :=
  hc.desc (pullCocone p.toNatTrans s)

theorem DirProbe.desc_fac {k : Type u} [Field k] {H : ℕ ⥤ Scheme.{u}} {c : Cocone H}
    (p : DirProbe k c) (hc : IsColimit c) (s : Cocone (directionalDiagram k)) (n : ℕ) :
    c.ι.app n ≫ p.desc hc s = p.stage n ≫ s.ι.app n :=
  hc.fac (pullCocone p.toNatTrans s) n

theorem DirProbe.desc_natural {k : Type u} [Field k] {H H' : ℕ ⥤ Scheme.{u}}
    {c : Cocone H} {c' : Cocone H'} (p : DirProbe k c) (p' : DirProbe k c')
    (hc : IsColimit c) (hc' : IsColimit c') (s : Cocone (directionalDiagram k))
    (g : c.pt ⟶ c'.pt) (hg : g ≫ p'.hom = p.hom)
    (h : ∀ n, ∃ v : H.obj n ⟶ H'.obj n, v ≫ c'.ι.app n = c.ι.app n ≫ g) :
    g ≫ p'.desc hc' s = p.desc hc s := by
  apply hc.hom_ext
  intro n
  obtain ⟨v,hv⟩ := h n
  have he : v ≫ p'.stage n = p.stage n := by
    letI : IsClosedImmersion ((directionalCocone k).ι.app n) := dirLeg_closed k n
    apply (cancel_mono ((directionalCocone k).ι.app n)).mp
    rw [Category.assoc, p'.fac, ← Category.assoc, hv, Category.assoc, hg, p.fac]
  rw [← Category.assoc, ← hv, Category.assoc, p'.desc_fac, ← Category.assoc, he, p.desc_fac]

theorem DirProbe.desc_cocone {k : Type u} [Field k] {H : ℕ ⥤ Scheme.{u}} {c : Cocone H}
    (p : DirProbe k c) (hc : IsColimit c) (s : Cocone (directionalDiagram k))
    (g : s.pt ⟶ (directionalCocone k).pt)
    (h : ∀ n, s.ι.app n ≫ g = (directionalCocone k).ι.app n) :
    p.desc hc s ≫ g = p.hom := by
  apply hc.hom_ext
  intro n
  rw [← Category.assoc, p.desc_fac, Category.assoc, h, p.fac]

theorem DirProbe.desc_postcomp {k : Type u} [Field k] {H : ℕ ⥤ Scheme.{u}} {c : Cocone H}
    (p : DirProbe k c) (hc : IsColimit c) (s t : Cocone (directionalDiagram k))
    (g : s.pt ⟶ t.pt) (h : ∀ n, s.ι.app n ≫ g = t.ι.app n) :
    p.desc hc s ≫ g = p.desc hc t := by
  apply hc.hom_ext
  intro n
  rw [← Category.assoc, p.desc_fac, Category.assoc, h, p.desc_fac]

def psStageLift {R S : Type u} [CommRing R] [CommRing S] (f : PowerSeries R →+* S)
    (n : ℕ) (hf : f PowerSeries.X ^ (n + 1) = 0) : psStage R n →+* S :=
  Ideal.Quotient.lift _ f (by
    rw [Ideal.span_singleton_pow]
    exact fun x hx => RingHom.mem_ker.mp
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa [RingHom.mem_ker] using hf)) hx))

theorem psStageLift_comp {R S : Type u} [CommRing R] [CommRing S] (f : PowerSeries R →+* S)
    (n : ℕ) (hf : f PowerSeries.X ^ (n + 1) = 0) :
    (psStageLift f n hf).comp (Ideal.Quotient.mk _) = f :=
  Ideal.Quotient.lift_comp_mk _ _ _

theorem psStage_mk_X_pow {R : Type u} [CommRing R] (n : ℕ) :
    (Ideal.Quotient.mk (psIdeal R ^ (n + 1))) PowerSeries.X ^ (n + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem psStage_nilpotent_of_dvd {R S : Type u} [CommRing R] [CommRing S]
    (f : PowerSeries R →+* PowerSeries S) (hf : PowerSeries.X ∣ f PowerSeries.X) (n : ℕ) :
    ((Ideal.Quotient.mk (psIdeal S ^ (n + 1))).comp f) PowerSeries.X ^ (n + 1) = 0 := by
  obtain ⟨b, hb⟩ := hf
  simp [hb, mul_pow, psStage_mk_X_pow]

theorem psCocone_natural {R S : Type u} [CommRing R] [CommRing S]
    (f : PowerSeries R →+* PowerSeries S) (hf : PowerSeries.X ∣ f PowerSeries.X) (n : ℕ) :
    ∃ v : (psDiagram S ⋙ Scheme.Spec).obj n ⟶ (psDiagram R ⋙ Scheme.Spec).obj n,
      v ≫ (psCocone R).ι.app n =
      (psCocone S).ι.app n ≫ Spec.map (CommRingCat.ofHom f) := by
  let g := psStageLift ((Ideal.Quotient.mk (psIdeal S ^ (n + 1))).comp f) n
    (psStage_nilpotent_of_dvd f hf n)
  refine ⟨Spec.map (CommRingCat.ofHom g), ?_⟩
  change Spec.map (CommRingCat.ofHom g) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal R ^ (n + 1)))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal S ^ (n + 1)))) ≫
      Spec.map (CommRingCat.ofHom f)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact psStageLift_comp ((Ideal.Quotient.mk (psIdeal S ^ (n + 1))).comp f) n
    (psStage_nilpotent_of_dvd f hf n)

def psProbe {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (a : PowerSeries k →ₐ[k] PowerSeries R)
    (ha : PowerSeries.X ∣ a PowerSeries.X)
    (q : (psCocone R).pt ⟶ (directionalCocone k).pt)
    (hq : q ≫ lineBase k (PowerSeries k) = Spec.map (CommRingCat.ofHom a.toRingHom)) :
    DirProbe k (psCocone R) := by
  let b (n : ℕ) := psStageLift ((Ideal.Quotient.mk (psIdeal R ^ (n + 1))).comp a.toRingHom)
    n (psStage_nilpotent_of_dvd a.toRingHom ha n)
  apply dirProbe_of_base k _ q (fun n => Spec.map (CommRingCat.ofHom (b n)))
  intro n
  rw [hq]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal R ^ (n + 1)))) ≫
      Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom (b n)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal k ^ (n + 1))))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (psStageLift_comp ((Ideal.Quotient.mk (psIdeal R ^ (n + 1))).comp a.toRingHom)
    n (psStage_nilpotent_of_dvd a.toRingHom ha n)).symm

def psAffineProbe (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (x : PowerSeries R) : DirProbe k (psCocone R) :=
  psProbe (PowerSeries.mapAlgHom (Algebra.ofId k R)) (by rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_X])
    (relativeLinePoint k x (PowerSeries.mapAlgHom (Algebra.ofId k R)))
    (pullback.lift_snd _ _ _)

theorem psMapAlgHom_comp_const {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) :
    (PowerSeries.mapAlgHom f).comp (PowerSeries.mapAlgHom (Algebra.ofId k R)) =
      PowerSeries.mapAlgHom (Algebra.ofId k S) := by
  apply AlgHom.ext
  intro q
  apply PowerSeries.ext
  intro n
  have hf := f.commutes (PowerSeries.coeff n q)
  rw [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.mapAlgHom_apply,
    PowerSeries.coeff_map]
  exact hf

theorem psAffineProbe_natural (k R S : Type u) [Field k] [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : PowerSeries R) (s : Cocone (directionalDiagram k)) :
    Spec.map (CommRingCat.ofHom (PowerSeries.map f.toRingHom)) ≫
        (psAffineProbe k R x).desc (psIsColimit R) s =
      (psAffineProbe k S (PowerSeries.map f.toRingHom x)).desc (psIsColimit S) s := by
  refine DirProbe.desc_natural
    (psAffineProbe k S (PowerSeries.map f.toRingHom x)) (psAffineProbe k R x)
    (psIsColimit S) (psIsColimit R) s _ ?_ ?_
  · change Spec.map (CommRingCat.ofHom (PowerSeries.mapAlgHom f).toRingHom) ≫
      relativeLinePoint k x (PowerSeries.mapAlgHom (Algebra.ofId k R)) = _
    rw [relativeLinePoint_natural, psMapAlgHom_comp_const]
    rfl
  · exact psCocone_natural _ (by rw [PowerSeries.map_X])

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial

theorem localSpec_range_in_open {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X) (V : X.Opens)
    (h : f (IsLocalRing.closedPoint R) ∈ V) : Set.range f ⊆ Set.range V.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open V.2 h

def sectionsToLocal {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X) (V : X.Opens)
    (h : f (IsLocalRing.closedPoint R) ∈ V) : Γ(V.toScheme, ⊤) →+* R :=
  ((IsOpenImmersion.lift V.ι f (localSpec_range_in_open f V h)).appTop ≫
    (Scheme.ΓSpecIso (.of R)).hom).hom

theorem sectionsToLocal_natural {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] {X : Scheme.{u}}
    (f : Spec (.of R) ⟶ X) (g : S →+* R)
    (f' : Spec (.of S) ⟶ X) (hf : Spec.map (CommRingCat.ofHom g) ≫ f' = f)
    (V : X.Opens) (h : f (IsLocalRing.closedPoint R) ∈ V)
    (h' : f' (IsLocalRing.closedPoint S) ∈ V) :
    g.comp (sectionsToLocal f' V h') = sectionsToLocal f V h := by
  let q := IsOpenImmersion.lift V.ι f (localSpec_range_in_open f V h)
  let q' := IsOpenImmersion.lift V.ι f' (localSpec_range_in_open f' V h')
  have he : Spec.map (CommRingCat.ofHom g) ≫ q' = q := by
    apply (cancel_mono V.ι).mp
    simpa only [q, q', Category.assoc, IsOpenImmersion.lift_fac] using hf
  change ((q'.appTop ≫ (Scheme.ΓSpecIso (.of S)).hom) ≫ CommRingCat.ofHom g).hom =
    (q.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Scheme.Hom.comp_appTop, he]

theorem psProbe_desc_closedPoint {k R : Type u} [Field k] [CommRing R] [IsLocalRing R]
    (p : DirProbe k (psCocone R)) (s : Cocone (directionalDiagram k))
    (a : PrimeSpectrum (psStage R 0))
    (ha : (psCocone R).ι.app 0 a = IsLocalRing.closedPoint (PowerSeries R)) :
    (p.desc (psIsColimit R) s) (IsLocalRing.closedPoint (PowerSeries R)) =
      s.ι.app 0 (p.stage 0 a) := by
  rw [← ha]
  exact congrArg (fun q : (psDiagram R ⋙ Scheme.Spec).obj 0 ⟶ s.pt => q a)
    (p.desc_fac (psIsColimit R) s 0)

theorem psAffineProbe_sections_natural (k R S : Type u) [Field k] [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : PowerSeries R) (s : Cocone (directionalDiagram k))
    (V : s.pt.Opens)
    (h : ((psAffineProbe k R x).desc (psIsColimit R) s) (IsLocalRing.closedPoint _) ∈ V)
    (h' : ((psAffineProbe k S (PowerSeries.map f.toRingHom x)).desc (psIsColimit S) s)
      (IsLocalRing.closedPoint _) ∈ V) :
    (PowerSeries.map f.toRingHom).comp
      (sectionsToLocal ((psAffineProbe k R x).desc (psIsColimit R) s) V h) =
        sectionsToLocal ((psAffineProbe k S (PowerSeries.map f.toRingHom x)).desc
          (psIsColimit S) s) V h' :=
  sectionsToLocal_natural _ _ _ (psAffineProbe_natural k R S f x s) V h' h

theorem basicOpen_restriction_fraction {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X) (U V : X.Opens) (hV : IsAffineOpen V)
    (hu : f (IsLocalRing.closedPoint R) ∈ U) (hv : f (IsLocalRing.closedPoint R) ∈ V)
    (t : Γ(V.toScheme, ⊤))
    (a : (V.toScheme.basicOpen t).toScheme ⟶ U.toScheme)
    (ha : a ≫ U.ι = (V.toScheme.basicOpen t).ι ≫ V.ι)
    (d : Spec (.of R) ⟶ (V.toScheme.basicOpen t).toScheme)
    (hd : d ≫ (V.toScheme.basicOpen t).ι ≫ V.ι = f)
    (r : Γ(U.toScheme, ⊤)) :
    ∃ (b : Γ(V.toScheme, ⊤)) (N : ℕ),
      sectionsToLocal f U hu r * sectionsToLocal f V hv t ^ N =
        sectionsToLocal f V hv b := by
  letI : IsAffine V.toScheme := hV
  let D := V.toScheme.basicOpen t
  let E := d.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom
  let q := IsOpenImmersion.lift U.ι f (localSpec_range_in_open f U hu)
  let q' := IsOpenImmersion.lift V.ι f (localSpec_range_in_open f V hv)
  have he : d ≫ a = q := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, ha, hd]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  have he' : d ≫ D.ι = q' := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hd]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  have hE : a.appTop ≫ E = q.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    rw [← Scheme.Hom.comp_appTop_assoc, he]
  have hE' : D.ι.appTop ≫ E = q'.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    rw [← Scheme.Hom.comp_appTop_assoc, he']
  have hmap (b : Γ(V.toScheme, ⊤)) :
      E (algebraMap Γ(V.toScheme, ⊤) Γ(D, ⊤) b) = sectionsToLocal f V hv b := by
    change (D.ι.appTop ≫ E) b = _
    rw [hE']
    rfl
  have hr : E (a.appTop r) = sectionsToLocal f U hu r := by
    change (a.appTop ≫ E) r = _
    rw [hE]
    rfl
  obtain ⟨N,b,hb⟩ := IsLocalization.Away.surj t (a.appTop r)
  refine ⟨b,N,?_⟩
  have hb' := congrArg E hb
  change E (a.appTop r * (algebraMap Γ(V.toScheme, ⊤) Γ(D, ⊤) t) ^ N) =
    E (algebraMap Γ(V.toScheme, ⊤) Γ(D, ⊤) b) at hb'
  rw [map_mul, map_pow, hr, hmap, hmap] at hb'
  exact hb'

end

section

open scoped Polynomial BigOperators WithZero Classical
open PowerSeries Polynomial
open Multiplicative

def rationalize (k : Type u) [Field k] :
    (PowerSeries k)[X] →+* PowerSeries (RatFunc k) :=
  (PowerSeries.map (algebraMap k[X] (RatFunc k))).comp (polynomialToSeries k)

theorem rationalize_surj_bounded (k : Type u) [Field k]
    (s : PowerSeries (RatFunc k)) (D : ℕ)
    (hreg : ∀ n, coeff n s ∈ Set.range (algebraMap k[X] (RatFunc k)))
    (hdeg : ∀ n, RatFunc.inftyValuation k (coeff n s) ≤
      (WithZero.exp (D : ℤ) : ℤᵐ⁰)) :
    ∃ P : (PowerSeries k)[X], rationalize k P = s ∧ P.natDegree ≤ D := by
  classical
  choose p hp using hreg
  have hpdeg (n : ℕ) : (p n).natDegree ≤ D := by
    by_cases h : p n = 0
    · simp [h]
    have hn := hdeg n
    rw [← hp n, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k h] at hn
    exact_mod_cast (WithZero.exp_le_exp.mp hn)
  let ps := PowerSeries.mk p
  obtain ⟨P, hP⟩ := (polynomialToSeries_image k ps).mpr ⟨D, by simpa [ps] using hpdeg⟩
  refine ⟨P, ?_, ?_⟩
  · apply PowerSeries.ext
    intro n
    simpa [rationalize, hP, ps] using hp n
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    apply PowerSeries.ext
    intro n
    rw [map_zero, ← coeff_polynomialToSeries, hP]
    simpa [ps] using Polynomial.coeff_eq_zero_of_natDegree_lt ((hpdeg n).trans_lt hi)

theorem coefficients_localize (k : Type u) [Field k]
    (s : PowerSeries (RatFunc k))
    (h : ∀ v : MaximalSpectrum k[X],
      ∀ n, coeff n s ∈ Localization.subalgebra.ofField (RatFunc k) _
        v.asIdeal.primeCompl_le_nonZeroDivisors) :
    ∀ n, coeff n s ∈ Set.range (algebraMap k[X] (RatFunc k)) := by
  intro n
  rw [← Algebra.mem_bot, ← MaximalSpectrum.iInf_localization_eq_bot k[X] (RatFunc k),
    Algebra.mem_iInf]
  exact fun v => h v n

theorem rationalize_bound (k : Type u) [Field k]
    (Q : (PowerSeries k)[X]) (D : ℕ) (hQ : Q.natDegree ≤ D) (n : ℕ) :
    RatFunc.inftyValuation k (coeff n (rationalize k Q)) ≤
      (WithZero.exp (D : ℤ) : ℤᵐ⁰) := by
  let q := coeff n (polynomialToSeries k Q)
  rw [show rationalize k Q =
    PowerSeries.map (algebraMap k[X] (RatFunc k)) (polynomialToSeries k Q) from rfl,
    PowerSeries.coeff_map]
  change RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) q) ≤ _
  by_cases h : q = 0
  · simp [h]
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k h]
  have hd : q.natDegree ≤ D := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change (coeff n (polynomialToSeries k Q)).coeff i = 0
    rw [coeff_polynomialToSeries, Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hi),
      map_zero]
  exact WithZero.exp_le_exp.mpr (by exact_mod_cast hd)

theorem rational_denominator_algebraizes (k : Type u) [Field k]
    (s : PowerSeries (RatFunc k)) (Q : (PowerSeries k)[X])
    (hinfty : ∀ n, RatFunc.inftyValuation k (coeff n s) ≤ 1)
    (hloc : ∀ v : MaximalSpectrum k[X], ∀ n,
      coeff n (rationalize k Q * s) ∈ Localization.subalgebra.ofField (RatFunc k) _
        v.asIdeal.primeCompl_le_nonZeroDivisors) :
    ∃ P : (PowerSeries k)[X], rationalize k P = rationalize k Q * s ∧ P.natDegree ≤ Q.natDegree := by
  apply rationalize_surj_bounded k _ _ (coefficients_localize k _ hloc)
  intro n
  rw [PowerSeries.coeff_mul]
  apply (RatFunc.inftyValuation k).map_sum_le
  intro i hi
  rw [map_mul]
  exact (mul_le_mul' (rationalize_bound k Q _ le_rfl i.1) (hinfty i.2)).trans_eq (mul_one _)

def localRationalFunctions (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    Subalgebra k[X] (RatFunc k) :=
  Localization.subalgebra.ofField (RatFunc k) _ v.asIdeal.primeCompl_le_nonZeroDivisors

def locallyRegularSeries (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    Subring (PowerSeries (RatFunc k)) :=
  (PowerSeries.map (localRationalFunctions k v).val.toRingHom).range

theorem mem_locallyRegularSeries (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (s : PowerSeries (RatFunc k)) :
    s ∈ locallyRegularSeries k v ↔ ∀ n, coeff n s ∈ localRationalFunctions k v := by
  change (∃ r, PowerSeries.map (localRationalFunctions k v).val.toRingHom r = s) ↔ _
  constructor
  · rintro ⟨r,rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (coeff n r).property
  · intro h
    refine ⟨PowerSeries.mk (fun n => ⟨coeff n s, h n⟩), ?_⟩
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl

theorem rationalize_mem_locallyRegularSeries (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (Q : (PowerSeries k)[X]) : rationalize k Q ∈ locallyRegularSeries k v := by
  apply (mem_locallyRegularSeries k v _).mpr
  intro n
  rw [show rationalize k Q =
    PowerSeries.map (algebraMap k[X] (RatFunc k)) (polynomialToSeries k Q) from rfl,
    PowerSeries.coeff_map]
  exact (localRationalFunctions k v).algebraMap_mem _

theorem rational_denominators_algebraize (k : Type u) [Field k]
    (s : PowerSeries (RatFunc k)) (E : Finset (MaximalSpectrum k[X]))
    (Q : MaximalSpectrum k[X] → (PowerSeries k)[X])
    (hinfty : ∀ n, RatFunc.inftyValuation k (coeff n s) ≤ 1)
    (hgood : ∀ v, v ∉ E → s ∈ locallyRegularSeries k v)
    (hbad : ∀ v, v ∈ E → rationalize k (Q v) * s ∈ locallyRegularSeries k v) :
    ∃ P : (PowerSeries k)[X],
      rationalize k P = rationalize k (∏ v ∈ E, Q v) * s ∧
      P.natDegree ≤ (∏ v ∈ E, Q v).natDegree := by
  apply rational_denominator_algebraizes k _ _ hinfty
  intro v
  apply (mem_locallyRegularSeries k v _).mp
  by_cases hv : v ∈ E
  · rw [← Finset.prod_erase_mul E Q hv, map_mul, mul_assoc]
    exact mul_mem (rationalize_mem_locallyRegularSeries k v _) (hbad v hv)
  · exact mul_mem (rationalize_mem_locallyRegularSeries k v _) (hgood v hv)

end

section

open scoped Polynomial BigOperators Classical
open Polynomial

theorem prime_polynomial_remainders (k : Type u) [Field k]
    (v : MaximalSpectrum k[X]) (p : k[X]) (e : ℕ) (hm : p.Monic)
    (hi : Irreducible p) (hpI : Ideal.span {p} = v.asIdeal) (he : 0 < e) :
    let A := Localization.AtPrime v.asIdeal
    let S := algebraMap k[X] A
    ∀ a : A, ∃ (q : A) (r : Fin (p ^ e).natDegree → k),
      a = S (p ^ e) * q + ∑ i, S (Polynomial.C (r i)) * S Polynomial.X ^ i.val := by
  dsimp only
  let A := Localization.AtPrime v.asIdeal
  let S := algebraMap k[X] A
  intro a
  obtain ⟨⟨b,g⟩, hb⟩ := IsLocalization.surj v.asIdeal.primeCompl a
  change a * S g = S b at hb
  have hg : IsCoprime p g := (hi.isCoprime_or_dvd g).resolve_right (by
    rw [← Ideal.mem_span_singleton, hpI]
    exact g.property)
  obtain ⟨v', w, hv⟩ := hg.pow_left (m := e)
  have hp := hm.pow e
  have hd : 0 < (p ^ e).natDegree := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_pos he hi.natDegree_pos
  have he : a = S (p ^ e) * (S v' * a) + S (w * b) := by
    calc
      a = (S (v' * p ^ e + w * g)) * a := by rw [hv, map_one, one_mul]
      _ = _ := by
        simp only [map_add, map_mul, map_pow, add_mul]
        rw [mul_right_comm (S w), mul_assoc (S w), hb]
        ring
  let f := w * b
  have hdeg : (f %ₘ (p ^ e)).natDegree < (p ^ e).natDegree := by
    by_cases hz : f %ₘ (p ^ e) = 0
    · simpa [hz] using hd
    · exact Polynomial.natDegree_lt_natDegree hz (Polynomial.degree_modByMonic_lt _ hp)
  have hpoly : f = p ^ e * (f /ₘ (p ^ e)) + f %ₘ (p ^ e) := (Polynomial.modByMonic_add_div f (p ^ e)).symm.trans (add_comm _ _)
  refine ⟨S v' * a + S (f /ₘ (p ^ e)), fun i => (f %ₘ (p ^ e)).coeff i, ?_⟩
  have hr : S (f %ₘ (p ^ e)) =
      ∑ i : Fin (p ^ e).natDegree, S (Polynomial.C ((f %ₘ (p ^ e)).coeff i)) * S Polynomial.X ^ i.val := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hdeg]
    simp only [map_sum, map_mul, map_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => S (Polynomial.C ((f %ₘ (p ^ e)).coeff i)) *
      S Polynomial.X ^ i) _).symm
  calc
    a = S (p ^ e) * (S v' * a) + S f := he
    _ = S (p ^ e) * (S v' * a) + S (p ^ e) * S (f /ₘ (p ^ e)) + S (f %ₘ (p ^ e)) := by
      conv_lhs => rw [hpoly, map_add, map_mul]
      ring
    _ = _ := by rw [hr, mul_add]

/- At a pole, the constant term of the local denominator is a unit times
a power of a monic irreducible polynomial. Successive remainders below
the degree of this power keep the lifted polynomial monic of fixed degree. -/
theorem prime_liftMonicDivisor (k : Type u) [Field k]
    (v : MaximalSpectrum k[X]) (p : k[X]) (e : ℕ) (hm : p.Monic)
    (hi : Irreducible p) (hpI : Ideal.span {p} = v.asIdeal) (he : 0 < e)
    (h : PowerSeries (Localization.AtPrime v.asIdeal))
    (a : (Localization.AtPrime v.asIdeal)ˣ)
    (ha : PowerSeries.constantCoeff h = ↑a * algebraMap k[X] (Localization.AtPrime v.asIdeal) (p ^ e)) :
    ∃ P : (PowerSeries k)[X], P.Monic ∧ P.natDegree = (p ^ e).natDegree ∧
      P.map (PowerSeries.constantCoeff (R := k)) = p ^ e ∧
      ∃ q : (PowerSeries (Localization.AtPrime v.asIdeal))ˣ,
        P.eval₂ (PowerSeries.map (algebraMap k (Localization.AtPrime v.asIdeal)))
          (PowerSeries.C (algebraMap k[X] (Localization.AtPrime v.asIdeal) Polynomial.X)) = h * ↑q := by
  let A := Localization.AtPrime v.asIdeal
  let S := algebraMap k[X] A
  let x := S Polynomial.X
  have hp := hm.pow e
  have hd : 0 < (p ^ e).natDegree := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_pos he hi.natDegree_pos
  have hev : Polynomial.eval₂RingHom (algebraMap k A) x = S := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (IsScalarTower.algebraMap_apply k k[X] A c).symm
    · simp [x]
  have hr (b : A) : ∃ (q : A) (r : Fin (p ^ e).natDegree → k),
      b = PowerSeries.constantCoeff h * q + ∑ i, algebraMap k A (r i) * x ^ i.val := by
    obtain ⟨q, r, hq⟩ := prime_polynomial_remainders k v p e hm hi hpI he b
    refine ⟨↑a⁻¹ * q, r, ?_⟩
    change b = S (p ^ e) * q + ∑ i, S (Polynomial.C (r i)) * x ^ i.val at hq
    have hc (c : k) : S (Polynomial.C c) = algebraMap k A c :=
      (IsScalarTower.algebraMap_apply k k[X] A c).symm
    have e : (↑a * S (p ^ e)) * (↑a⁻¹ * q) = S (p ^ e) * q := by
      calc
        _ = (↑a * ↑a⁻¹) * (S (p ^ e) * q) := by ring
        _ = _ := by rw [Units.mul_inv, one_mul]
    rw [ha, e]
    simpa only [hc] using hq
  have h₀ : (p ^ e).eval₂ (algebraMap k A) x = PowerSeries.constantCoeff h * ↑a⁻¹ := by
    change Polynomial.eval₂RingHom (algebraMap k A) x (p ^ e) = _
    rw [hev, ha, mul_right_comm, Units.mul_inv, one_mul]
  obtain ⟨P, hPm, hPp, q, hq⟩ := liftMonicDivisor h x (p ^ e) hp hd hr (↑a⁻¹) h₀
  have hdeg : P.natDegree = (p ^ e).natDegree := by
    rw [← hPp]
    exact (hPm.natDegree_map _).symm
  have hcoeff : PowerSeries.constantCoeff q = (↑a⁻¹ : A) := by
    let : IsDomain A := IsLocalization.isDomain_of_atPrime A v.asIdeal
    have hS : Function.Injective S :=
      IsLocalization.injective A v.asIdeal.primeCompl_le_nonZeroDivisors
    have hne : PowerSeries.constantCoeff h ≠ 0 :=
      by rw [ha]; exact mul_ne_zero a.ne_zero (fun h => hp.ne_zero (hS (h.trans (map_zero S).symm)))
    apply mul_left_cancel₀ hne
    rw [← h₀]
    let E := Polynomial.eval₂RingHom (PowerSeries.map (algebraMap k A)) (PowerSeries.C x)
    have hc : (PowerSeries.constantCoeff (R := A)).comp E =
        S.comp (Polynomial.mapRingHom (PowerSeries.constantCoeff (R := k))) := by
      rw [← hev]
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, E, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C]
        simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
          PowerSeries.coeff_map (algebraMap k A) 0 c
      · simp [E]
    have he := congrArg (PowerSeries.constantCoeff (R := A)) hq
    rw [map_mul] at he
    change ((PowerSeries.constantCoeff (R := A)).comp E) P = _ at he
    rw [hc, RingHom.comp_apply, Polynomial.coe_mapRingHom, hPp] at he
    change _ = Polynomial.eval₂RingHom (algebraMap k A) x (p ^ e)
    rw [hev]
    exact he.symm
  have hu : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.mpr (hcoeff.symm ▸ a⁻¹.isUnit)
  refine ⟨P, hPm, hdeg, hPp, hu.unit, ?_⟩
  rw [hu.unit_spec]
  exact hq

theorem prime_factor_nonzero (k : Type u) [Field k]
    (v : MaximalSpectrum k[X]) (p : k[X]) (hi : Irreducible p)
    (hpI : Ideal.span {p} = v.asIdeal)
    (r : Localization.AtPrime v.asIdeal) (hr : r ≠ 0) :
    ∃ (e : ℕ) (a : (Localization.AtPrime v.asIdeal)ˣ),
      r = ↑a * algebraMap k[X] (Localization.AtPrime v.asIdeal) (p ^ e) := by
  let A := Localization.AtPrime v.asIdeal
  let S := algebraMap k[X] A
  let : IsDomain A := IsLocalization.isDomain_of_atPrime A v.asIdeal
  obtain ⟨⟨b,g⟩, hb⟩ := IsLocalization.surj v.asIdeal.primeCompl r
  change r * S g = S b at hb
  have hg : IsUnit (S g) := (IsLocalization.AtPrime.isUnit_to_map_iff A v.asIdeal _).mpr g.property
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb
    exact (mul_ne_zero hr hg.ne_zero) hb
  have hfin : FiniteMultiplicity p b := by
    refine ⟨b.natDegree, ?_⟩
    intro h
    have hdeg := Polynomial.natDegree_le_of_dvd h hb₀
    rw [Polynomial.natDegree_pow] at hdeg
    have hpos := hi.natDegree_pos
    nlinarith
  obtain ⟨c, hc, hnc⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit (S c) := (IsLocalization.AtPrime.isUnit_to_map_iff A v.asIdeal _).mpr (by
    change c ∉ v.asIdeal
    rwa [← hpI, Ideal.mem_span_singleton])
  let e := multiplicity p b
  refine ⟨e, hu.unit * hg.unit⁻¹, ?_⟩
  have hinv : (↑hg.unit⁻¹ : A) * S g = 1 :=
    (congrArg (fun x : A => (↑hg.unit⁻¹ : A) * x) hg.unit_spec).symm.trans (Units.inv_mul _)
  apply mul_right_cancel₀ hg.ne_zero
  calc
    r * S g = S b := hb
    _ = S (p ^ e) * S c := (congrArg S hc).trans (map_mul S _ _)
    _ = (S c * (↑hg.unit⁻¹ * S g)) * S (p ^ e) := by rw [hinv, mul_one, mul_comm]
    _ = ↑(hu.unit * hg.unit⁻¹) * S (p ^ e) * S g := by rw [Units.val_mul, hu.unit_spec]; ring

theorem prime_algebraize_divisor (k : Type u) [Field k]
    (v : MaximalSpectrum k[X]) (p : k[X]) (hm : p.Monic)
    (hi : Irreducible p) (hpI : Ideal.span {p} = v.asIdeal)
    (h : PowerSeries (Localization.AtPrime v.asIdeal)) (hh : PowerSeries.constantCoeff h ≠ 0) :
    ∃ (e : ℕ) (P : (PowerSeries k)[X]), P.Monic ∧ P.natDegree = (p ^ e).natDegree ∧
      P.map (PowerSeries.constantCoeff (R := k)) = p ^ e ∧
      ∃ q : (PowerSeries (Localization.AtPrime v.asIdeal))ˣ,
        P.eval₂ (PowerSeries.map (algebraMap k (Localization.AtPrime v.asIdeal)))
          (PowerSeries.C (algebraMap k[X] (Localization.AtPrime v.asIdeal) Polynomial.X)) =
            h * ↑q := by
  obtain ⟨e,a,ha⟩ := prime_factor_nonzero k v p hi hpI (PowerSeries.constantCoeff h) hh
  cases e with
  | zero =>
    have hu : IsUnit h := PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [ha] using a.isUnit)
    refine ⟨0, 1, by simp, by simp, by simp, hu.unit⁻¹, ?_⟩
    rw [Polynomial.eval₂_one]
    exact (Units.mul_inv hu.unit).symm.trans (congrArg (fun q : PowerSeries (Localization.AtPrime v.asIdeal) => q * (↑hu.unit⁻¹ : PowerSeries (Localization.AtPrime v.asIdeal))) hu.unit_spec)
  | succ e =>
    exact ⟨e + 1, prime_liftMonicDivisor k v p (e + 1) hm hi hpI (Nat.succ_pos e) h a ha⟩

end

section

open scoped Polynomial BigOperators WithZero Classical
open Polynomial PowerSeries

abbrev localPolynomialRing (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :=
  Localization.AtPrime v.asIdeal

def localRationalEquiv (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    localPolynomialRing k v ≃ₐ[k[X]] localRationalFunctions k v :=
  by
    unfold localRationalFunctions
    exact IsLocalization.algEquiv v.asIdeal.primeCompl _ _

def localRationalInclusion (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    localPolynomialRing k v →ₐ[k] RatFunc k :=
  ((localRationalFunctions k v).val.comp (localRationalEquiv k v).toAlgHom).restrictScalars k

theorem localRationalInclusion_X (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    localRationalInclusion k v (algebraMap k[X] (localPolynomialRing k v) Polynomial.X) =
      RatFunc.X := by
  change ((localRationalFunctions k v).val.comp (localRationalEquiv k v).toAlgHom)
    (algebraMap k[X] (localPolynomialRing k v) Polynomial.X) = _
  rw [AlgHom.commutes, RatFunc.algebraMap_X]

theorem localSeries_mem (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (r : PowerSeries (localPolynomialRing k v)) :
    PowerSeries.map (localRationalInclusion k v).toRingHom r ∈ locallyRegularSeries k v := by
  apply (mem_locallyRegularSeries k v _).mpr
  intro n
  rw [PowerSeries.coeff_map]
  exact ((localRationalEquiv k v) (PowerSeries.coeff n r)).property

theorem localRationalInclusion_eval (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (P : (PowerSeries k)[X]) :
    PowerSeries.map (localRationalInclusion k v).toRingHom
      (P.eval₂ (PowerSeries.map (algebraMap k (localPolynomialRing k v)))
        (PowerSeries.C (algebraMap k[X] (localPolynomialRing k v) Polynomial.X))) =
      rationalize k P := by
  let B := localPolynomialRing k v
  let j := localRationalInclusion k v
  let f := Polynomial.eval₂RingHom (PowerSeries.map (algebraMap k B))
    (PowerSeries.C (algebraMap k[X] B Polynomial.X))
  have he : (PowerSeries.map j.toRingHom).comp f = rationalize k := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [rationalize, RingHom.comp_apply, f, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, polynomialToSeries]
      apply PowerSeries.ext
      intro n
      simp only [PowerSeries.coeff_map]
      exact (j.commutes _).trans (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) _)
    · simp only [f, j, rationalize, polynomialToSeries, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, PowerSeries.map_C]
      change PowerSeries.C (localRationalInclusion k v
        (algebraMap k[X] (localPolynomialRing k v) Polynomial.X)) = _
      rw [localRationalInclusion_X, RatFunc.algebraMap_X]
  exact DFunLike.congr_fun he P

theorem local_power_clears (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (P : (PowerSeries k)[X]) (h b : PowerSeries (localPolynomialRing k v))
    (q : (PowerSeries (localPolynomialRing k v))ˣ)
    (hP : P.eval₂ (PowerSeries.map (algebraMap k (localPolynomialRing k v)))
      (PowerSeries.C (algebraMap k[X] (localPolynomialRing k v) Polynomial.X)) = h * ↑q)
    (s : PowerSeries (RatFunc k)) (N : ℕ)
    (hs : s * PowerSeries.map (localRationalInclusion k v).toRingHom h ^ N =
      PowerSeries.map (localRationalInclusion k v).toRingHom b) :
    rationalize k (P ^ N) * s ∈ locallyRegularSeries k v := by
  let F := PowerSeries.map (localRationalInclusion k v).toRingHom
  have he : rationalize k P = F (h * ↑q) := by
    rw [← localRationalInclusion_eval k v P, hP]
  rw [map_pow, he, map_mul, mul_pow]
  change (F h ^ N * F ↑q ^ N) * s ∈ _
  rw [mul_assoc, mul_comm (F ↑q ^ N), ← mul_assoc, mul_comm (F h ^ N), hs, ← map_pow, ← map_mul]
  exact localSeries_mem k v _

end

section

open scoped Polynomial
open IsDedekindDomain

theorem polynomial_maximal_ne_bot (k : Type u) [Field k]
    (v : MaximalSpectrum k[X]) : v.asIdeal ≠ ⊥ := by
  intro h
  have hm := v.isMaximal
  rw [h] at hm
  have hs : (Ideal.span {Polynomial.X} : Ideal k[X]) ≠ ⊤ :=
    fun he => Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.mp he)
  have he := hm.eq_of_le hs bot_le
  exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp he.symm)

theorem finite_polynomial_maximals_containing (k : Type u) [Field k]
    (f : k[X]) (hf : f ≠ 0) : {v : MaximalSpectrum k[X] | f ∈ v.asIdeal}.Finite := by
  let e (v : MaximalSpectrum k[X]) : HeightOneSpectrum k[X] :=
    ⟨v.asIdeal, v.isMaximal.isPrime, polynomial_maximal_ne_bot k v⟩
  have he : Function.Injective e := fun a b h => MaximalSpectrum.ext (congrArg (·.asIdeal) h)
  apply Set.Finite.of_finite_image _ he.injOn
  apply (Ideal.finite_factors (I := Ideal.span {f}) (by
    change Ideal.span {f} ≠ ⊥
    exact fun h => hf (Ideal.span_singleton_eq_bot.mp h))).subset
  rintro _ ⟨v,hv,rfl⟩
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv)

theorem monic_maximal_generator (k : Type u) [Field k]
    (v : MaximalSpectrum k[X]) :
    ∃ p : k[X], p.Monic ∧ Irreducible p ∧ Ideal.span {p} = v.asIdeal := by
  classical
  let g := Submodule.IsPrincipal.generator v.asIdeal
  have hg : Ideal.span {g} = v.asIdeal := Ideal.span_singleton_generator _
  have hg₀ : g ≠ 0 := by
    intro h
    have hb := polynomial_maximal_ne_bot k v
    rw [← hg, h, Ideal.span_singleton_eq_bot.mpr rfl] at hb
    exact hb rfl
  let p := normalize g
  have hp : Ideal.span {p} = v.asIdeal := by
    rw [← hg, Ideal.span_singleton_eq_span_singleton]
    exact (associated_normalize g).symm
  exact ⟨p, Polynomial.monic_normalize hg₀,
    Ideal.irreducible_of_isMaximal_span_singleton (fun h => hg₀ (normalize_eq_zero.mp h)) (hp.symm ▸ v.isMaximal), hp⟩

end

section

open scoped Polynomial BigOperators WithZero Classical
open Polynomial PowerSeries

theorem rationalize_eq_eval₂ (k : Type u) [Field k] :
    rationalize k =
      Polynomial.eval₂RingHom (PowerSeries.map (algebraMap k (RatFunc k)))
        (PowerSeries.C RatFunc.X) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [rationalize, polynomialToSeries, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) _).symm
  · simp [rationalize, polynomialToSeries, RatFunc.algebraMap_X]

theorem rationalize_injective (k : Type u) [Field k] : Function.Injective (rationalize k) := by
  intro p q h
  apply polynomialToSeries_injective
  apply PowerSeries.ext
  intro n
  apply IsFractionRing.injective k[X] (RatFunc k)
  simpa [rationalize] using congrArg (PowerSeries.coeff n) h

theorem rationalize_constantCoeff (k : Type u) [Field k] (p : (PowerSeries k)[X]) :
    PowerSeries.constantCoeff (rationalize k p) =
      algebraMap k[X] (RatFunc k) (p.map PowerSeries.constantCoeff) := by
  have he :
      (PowerSeries.constantCoeff (R := RatFunc k)).comp (rationalize k) =
        (algebraMap k[X] (RatFunc k)).comp
          (Polynomial.mapRingHom PowerSeries.constantCoeff) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [rationalize_eq_eval₂]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) _).symm
    · rw [rationalize_eq_eval₂]
      simp [RatFunc.algebraMap_X]
  exact DFunLike.congr_fun he p

theorem rationalize_isUnit_of_monic (k : Type u) [Field k]
    (p : (PowerSeries k)[X]) (hp : p.Monic) : IsUnit (rationalize k p) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, rationalize_constantCoeff]
  apply isUnit_iff_ne_zero.mpr
  simpa only [map_zero] using (IsFractionRing.injective k[X] (RatFunc k)).ne (hp.map PowerSeries.constantCoeff).ne_zero

def reversedRationalize (k : Type u) [Field k] :
    (PowerSeries k)[X] →+* PowerSeries (RatFunc k) :=
  Polynomial.eval₂RingHom (PowerSeries.map (algebraMap k (RatFunc k)))
    (PowerSeries.C (RatFunc.X⁻¹))

theorem reversedRationalize_reflect (k : Type u) [Field k] (D : ℕ)
    (P : (PowerSeries k)[X]) (hP : P.natDegree ≤ D) :
    reversedRationalize k (P.reflect D) * (PowerSeries.C RatFunc.X) ^ D = rationalize k P := by
  let x : (PowerSeries (RatFunc k))ˣ :=
    Units.map PowerSeries.C.toMonoidHom (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hx : (↑x : PowerSeries (RatFunc k)) = PowerSeries.C RatFunc.X := rfl
  have hxi : (↑x⁻¹ : PowerSeries (RatFunc k)) = PowerSeries.C RatFunc.X⁻¹ := rfl
  letI : Invertible (PowerSeries.C (RatFunc.X : RatFunc k)) := hx ▸ x.invertible
  have hi : ⅟(PowerSeries.C (RatFunc.X : RatFunc k)) = ↑x⁻¹ := by
    apply invOf_eq_right_inv
    exact hx ▸ Units.mul_inv x
  rw [rationalize_eq_eval₂, reversedRationalize, Polynomial.coe_eval₂RingHom,
    Polynomial.coe_eval₂RingHom, ← hxi, ← hi]
  exact Polynomial.eval₂_reflect_mul_pow _ _ D P hP

theorem reversedRationalize_injective (k : Type u) [Field k] :
    Function.Injective (reversedRationalize k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  have he := reversedRationalize_reflect k P.natDegree P.reverse (reverse_natDegree_le P)
  rw [show P.reverse.reflect P.natDegree = P from
    reflect_reflect, hP, zero_mul] at he
  have h := (rationalize_injective k) (he.symm.trans (map_zero _).symm)
  exact reverse_eq_zero.mp h

theorem reversedRationalize_isUnit_of_monic (k : Type u) [Field k]
    (P : (PowerSeries k)[X]) (hP : P.Monic) : IsUnit (reversedRationalize k P.reverse) := by
  apply isUnit_of_dvd_unit
    (show reversedRationalize k P.reverse ∣ rationalize k P from
      ⟨_, (reversedRationalize_reflect k _ P le_rfl).symm⟩)
  exact rationalize_isUnit_of_monic k P hP

def reverseChartMap (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : IsUnit (reversedRationalize k W)) :
    Localization.Away W →+* PowerSeries (RatFunc k) :=
  IsLocalization.Away.lift W hW

theorem reverseChartMap_injective (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : IsUnit (reversedRationalize k W)) :
    Function.Injective (reverseChartMap k W hW) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj W a
  have hf := congrArg (reverseChartMap k W hW) hb
  rw [map_mul, ha, zero_mul] at hf
  change 0 = IsLocalization.Away.lift W hW (algebraMap _ (Localization.Away W) b) at hf
  rw [IsLocalization.Away.lift_eq] at hf
  have h := (reversedRationalize_injective k) (hf.symm.trans (map_zero _).symm)
  rw [h, map_zero] at hb
  exact IsUnit.mul_right_cancel ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away W) W).pow n)
    (hb.trans (zero_mul _).symm)

theorem reversed_fraction_in_range (k : Type u) [Field k]
    (W Q P : (PowerSeries k)[X]) (hW : IsUnit (reversedRationalize k W))
    (hQ : IsUnit (algebraMap _ (Localization.Away W) Q.reverse))
    (hP : P.natDegree ≤ Q.natDegree) (s : PowerSeries (RatFunc k))
    (hs : rationalize k P = rationalize k Q * s) :
    s ∈ Set.range (reverseChartMap k W hW) := by
  let F := reverseChartMap k W hW
  let L := algebraMap ((PowerSeries k)[X]) (Localization.Away W)
  refine ⟨L (P.reflect Q.natDegree) * (↑hQ.unit⁻¹ : Localization.Away W), ?_⟩
  have hF (x : (PowerSeries k)[X]) : F (L x) = reversedRationalize k x :=
    IsLocalization.Away.lift_eq W hW x
  have hu : IsUnit (F (L Q.reverse)) := hQ.map F
  have h0 : (F (L Q.reverse)) * F (↑hQ.unit⁻¹ : Localization.Away W) = 1 := by
    rw [← map_mul]
    exact (congrArg F ((congrArg (fun q => q * (↑hQ.unit⁻¹ : Localization.Away W))
      hQ.unit_spec).symm.trans (Units.mul_inv _))).trans (map_one _)
  have he : reversedRationalize k (P.reflect Q.natDegree) =
      reversedRationalize k Q.reverse * s := by
    have huX : IsUnit (PowerSeries.C (RatFunc.X : RatFunc k)) :=
      (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero).map PowerSeries.C
    apply mul_right_cancel₀ (huX.pow Q.natDegree).ne_zero
    rw [reversedRationalize_reflect k _ _ hP, hs, mul_right_comm]
    rw [show reversedRationalize k Q.reverse * (PowerSeries.C RatFunc.X) ^ Q.natDegree =
      rationalize k Q from reversedRationalize_reflect k _ Q le_rfl]
  change F _ = s
  apply mul_right_cancel₀ hu.ne_zero
  rw [map_mul, hF, he, ← hF]
  calc
    _ = (F (L Q.reverse) * F (↑hQ.unit⁻¹ : Localization.Away W)) *
        (s * F (L Q.reverse)) := by ring
    _ = _ := by rw [h0, one_mul]

def chartDenominator {ι : Type*} (k : Type u) [Field k]
    (E : Finset ι) (Q : ι → (PowerSeries k)[X]) :
    (PowerSeries k)[X] := ∏ v ∈ E, (Q v).reverse

theorem chartDenominator_isUnit {ι : Type*} (k : Type u) [Field k]
    (E : Finset ι) (Q : ι → (PowerSeries k)[X]) (hQ : ∀ v ∈ E, (Q v).Monic) :
    IsUnit (reversedRationalize k (chartDenominator k E Q)) := by
  rw [chartDenominator, map_prod]
  exact IsUnit.prod_iff.mpr fun v hv => reversedRationalize_isUnit_of_monic k (Q v) (hQ v hv)

theorem reverse_prod_of_powers {ι : Type*} (k : Type u) [Field k]
    (E : Finset ι) (Q : ι → (PowerSeries k)[X]) (N : ι → ℕ) :
    (∏ v ∈ E, Q v ^ N v).reverse = ∏ v ∈ E, (Q v).reverse ^ N v := by
  have hone : (1 : (PowerSeries k)[X]).reverse = 1 := by
    simpa only [Polynomial.C_1] using (Polynomial.reverse_C (1 : PowerSeries k))
  have hpower (P : (PowerSeries k)[X]) (n : ℕ) : (P ^ n).reverse = P.reverse ^ n := by
    induction n with
    | zero => simp [hone]
    | succ n ih => simp [pow_succ, ih]
  induction E using Finset.induction_on with
  | empty => simp [hone]
  | insert v E hv ih => simp [Finset.prod_insert hv, ih, hpower]

theorem invert_chart_factors {ι : Type*} (k : Type u) [Field k]
    (E : Finset ι) (Q : ι → (PowerSeries k)[X]) (N : ι → ℕ) :
    IsUnit (algebraMap ((PowerSeries k)[X]) (Localization.Away (chartDenominator k E Q))
      (∏ v ∈ E, Q v ^ N v).reverse) := by
  rw [reverse_prod_of_powers, map_prod]
  apply IsUnit.prod_iff.mpr
  intro v hv
  rw [map_pow]
  apply IsUnit.pow
  exact IsLocalization.Away.isUnit_of_dvd (x := chartDenominator k E Q)
    (Finset.dvd_prod_of_mem _ hv)

theorem algebraize_into_reverseChart (k : Type u) [Field k]
    (s : PowerSeries (RatFunc k)) (E : Finset (MaximalSpectrum k[X]))
    (Q : MaximalSpectrum k[X] → (PowerSeries k)[X])
    (N : MaximalSpectrum k[X] → ℕ) (hQ : ∀ v ∈ E, (Q v).Monic)
    (hinfty : ∀ n, RatFunc.inftyValuation k (coeff n s) ≤ 1)
    (hgood : ∀ v, v ∉ E → s ∈ locallyRegularSeries k v)
    (hbad : ∀ v, v ∈ E → rationalize k (Q v ^ N v) * s ∈ locallyRegularSeries k v) :
    s ∈ Set.range (reverseChartMap k (chartDenominator k E Q)
      (chartDenominator_isUnit k E Q hQ)) := by
  obtain ⟨P,hP,hdeg⟩ := rational_denominators_algebraize k s E (fun v => Q v ^ N v)
    hinfty hgood hbad
  exact reversed_fraction_in_range k _ _ P _ (invert_chart_factors k E Q N) hdeg s hP

end

section

open Polynomial PowerSeries
open scoped Classical Polynomial

def algebraizeSectionsInReverseChart {S : Type v} [CommRing S]
    (k : Type u) [Field k] (f : S →+* PowerSeries (RatFunc k))
    (E : Finset (MaximalSpectrum k[X])) (Q : MaximalSpectrum k[X] → (PowerSeries k)[X])
    (hQ : ∀ v ∈ E, (Q v).Monic)
    (h : ∀ r, f r ∈ Set.range
      (reverseChartMap k (chartDenominator k E Q) (chartDenominator_isUnit k E Q hQ))) :
    S →+* Localization.Away (chartDenominator k E Q) := by
  let F := reverseChartMap k (chartDenominator k E Q) (chartDenominator_isUnit k E Q hQ)
  let hF := reverseChartMap_injective k _ (chartDenominator_isUnit k E Q hQ)
  let e := RingEquiv.ofLeftInverse hF.hasLeftInverse.choose_spec
  exact e.symm.toRingHom.comp (f.codRestrict F.range h)

theorem algebraizeSectionsInReverseChart_comp {S : Type v} [CommRing S]
    (k : Type u) [Field k] (f : S →+* PowerSeries (RatFunc k))
    (E : Finset (MaximalSpectrum k[X])) (Q : MaximalSpectrum k[X] → (PowerSeries k)[X])
    (hQ : ∀ v ∈ E, (Q v).Monic)
    (h : ∀ r, f r ∈ Set.range
      (reverseChartMap k (chartDenominator k E Q) (chartDenominator_isUnit k E Q hQ))) :
    (reverseChartMap k _ (chartDenominator_isUnit k E Q hQ)).comp
      (algebraizeSectionsInReverseChart k f E Q hQ h) = f := by
  apply RingHom.ext
  intro r
  let F := reverseChartMap k (chartDenominator k E Q) (chartDenominator_isUnit k E Q hQ)
  let hF := reverseChartMap_injective k _ (chartDenominator_isUnit k E Q hQ)
  let e : Localization.Away (chartDenominator k E Q) ≃+* F.range :=
    RingEquiv.ofLeftInverse hF.hasLeftInverse.choose_spec
  let a : F.range := ⟨f r,h r⟩
  change F (e.symm a) = f r
  exact congrArg Subtype.val (e.toEquiv.apply_symm_apply a)

theorem chartDenominator_coeff_zero {ι : Type v} (k : Type u) [Field k]
    (E : Finset ι) (Q : ι → (PowerSeries k)[X]) (hQ : ∀ v ∈ E, (Q v).Monic) :
    (chartDenominator k E Q).coeff 0 = 1 := by
  change Polynomial.constantCoeff (chartDenominator k E Q) = 1
  simp only [chartDenominator, map_prod, Polynomial.constantCoeff_apply,
    Polynomial.coeff_zero_reverse]
  exact Finset.prod_eq_one fun v hv => hQ v hv

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial WithZero Classical

def relativeLineReversePoint (k : Type u) [Field k]
    {A R : Type u} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (x : R) (b : A →ₐ[k] R) : Spec (.of R) ⟶ relativeLine k A :=
  pullback.lift
    (affineTuple k 1 ![x, 1] (affineTuple_span_of_unit (i := 1) isUnit_one))
    (Spec.map (CommRingCat.ofHom b.toRingHom))
    (by
      rw [affineTuple_over, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext b.comp_algebraMap.symm))

theorem relativeLineReversePoint_natural (k : Type u) [Field k]
    {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    [Algebra k A] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : R) (b : A →ₐ[k] R) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ relativeLineReversePoint k x b =
      relativeLineReversePoint k (f x) (f.comp b) := by
  apply pullback.hom_ext
  · simp only [relativeLineReversePoint, Category.assoc, pullback.lift_fst]
    have h : f ∘ (![x, 1] : Fin 2 → R) = ![f x, 1] := by
      ext i
      fin_cases i <;> simp
    have hb := affineTuple_span_of_unit (x := (![f x,1] : Fin 2 → S)) (i := 1) isUnit_one
    exact (affineTuple_natural k f 1 _ _ (h.symm ▸ hb)).trans (by congr)
  · simp only [relativeLineReversePoint, Category.assoc, pullback.lift_snd, ← Spec.map_comp]
    rfl

theorem relativeLineReversePoint_unit (k : Type u) [Field k]
    {A R : Type u} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (x : Rˣ) (b : A →ₐ[k] R) :
    relativeLineReversePoint k (↑x : R) b = relativeLinePoint k (↑x⁻¹ : R) b := by
  apply pullback.hom_ext
  · simp only [relativeLineReversePoint, relativeLinePoint, pullback.lift_fst]
    apply affineTuple_scale_global k 1 _ _ _ _ x⁻¹
    intro i
    fin_cases i <;> simp
  · simp only [relativeLineReversePoint, relativeLinePoint, pullback.lift_snd]

def psReverseProbe (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (x : PowerSeries R) : DirProbe k (psCocone R) :=
  psProbe (PowerSeries.mapAlgHom (Algebra.ofId k R)) (by rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_X])
    (relativeLineReversePoint k x (PowerSeries.mapAlgHom (Algebra.ofId k R)))
    (pullback.lift_snd _ _ _)

theorem psReverseProbe_natural (k R S : Type u) [Field k] [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : PowerSeries R) (s : Cocone (directionalDiagram k)) :
    Spec.map (CommRingCat.ofHom (PowerSeries.map f.toRingHom)) ≫
        (psReverseProbe k R x).desc (psIsColimit R) s =
      (psReverseProbe k S (PowerSeries.map f.toRingHom x)).desc (psIsColimit S) s := by
  refine DirProbe.desc_natural
    (psReverseProbe k S (PowerSeries.map f.toRingHom x)) (psReverseProbe k R x)
    (psIsColimit S) (psIsColimit R) s _ ?_ ?_
  · change Spec.map (CommRingCat.ofHom (PowerSeries.mapAlgHom f).toRingHom) ≫
      relativeLineReversePoint k x (PowerSeries.mapAlgHom (Algebra.ofId k R)) = _
    rw [relativeLineReversePoint_natural, psMapAlgHom_comp_const]
    rfl
  · exact psCocone_natural _ (by rw [PowerSeries.map_X])

theorem psProbes_compare (k R : Type u) [Field k] [CommRing R]
    [IsLocalRing R] [Algebra k R] (x : (PowerSeries R)ˣ)
    (s : Cocone (directionalDiagram k)) :
    (psReverseProbe k R (↑x : PowerSeries R)).desc (psIsColimit R) s =
      (psAffineProbe k R (↑x⁻¹ : PowerSeries R)).desc (psIsColimit R) s := by
  have h : (𝟙 (psCocone R).pt) ≫ (psReverseProbe k R (↑x : PowerSeries R)).hom =
      (psAffineProbe k R (↑x⁻¹ : PowerSeries R)).hom := by
    rw [Category.id_comp]
    exact relativeLineReversePoint_unit _ _ _
  simpa only [Category.id_comp, Category.comp_id] using
    DirProbe.desc_natural (psAffineProbe k R (↑x⁻¹ : PowerSeries R))
      (psReverseProbe k R (↑x : PowerSeries R)) (psIsColimit R) (psIsColimit R)
      s (𝟙 _) h (fun n => ⟨𝟙 _, by simp⟩)

abbrev infinityLocal (k : Type u) [Field k] :=
  (RatFunc.inftyValuation k).valuationSubring

instance (k : Type u) [Field k] : Algebra k (infinityLocal k) :=
  ((algebraMap k (RatFunc k)).codRestrict (infinityLocal k).toSubring (by
    intro a
    change RatFunc.inftyValuation k (algebraMap k (RatFunc k) a) ≤ 1
    by_cases h : a = 0
    · simp [h]
    · change RatFunc.inftyValuation k (RatFunc.C a) ≤ 1
      exact le_of_eq (RatFunc.inftyValuation.C k h))).toAlgebra

def infinityInclusion (k : Type u) [Field k] : infinityLocal k →ₐ[k] RatFunc k where
  toRingHom := (infinityLocal k).toSubring.subtype
  commutes' _ := rfl

def infinityCoordinate (k : Type u) [Field k] : infinityLocal k :=
  ⟨RatFunc.X⁻¹, by
    change RatFunc.inftyValuation k ((RatFunc.X : RatFunc k)⁻¹) ≤ 1
    rw [← one_div, RatFunc.inftyValuation.X_inv]
    exact WithZero.exp_le_exp.mpr (by norm_num)⟩

theorem infinityProbe_sections_bound (k : Type u) [Field k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h : ((psAffineProbe k (infinityLocal k) (PowerSeries.C (infinityCoordinate k))).desc
      (psIsColimit (infinityLocal k)) s) (IsLocalRing.closedPoint _) ∈ V)
    (h' : ((psAffineProbe k (RatFunc k) (PowerSeries.C (RatFunc.X⁻¹))).desc
      (psIsColimit (RatFunc k)) s) (IsLocalRing.closedPoint _) ∈ V)
    (r : Γ(V.toScheme, ⊤)) (n : ℕ) :
    RatFunc.inftyValuation k (PowerSeries.coeff n
      (sectionsToLocal ((psAffineProbe k (RatFunc k) (PowerSeries.C RatFunc.X⁻¹)).desc
        (psIsColimit (RatFunc k)) s) V h' r)) ≤ 1 := by
  have e : Spec.map (CommRingCat.ofHom (PowerSeries.map (infinityInclusion k).toRingHom)) ≫
      (psAffineProbe k (infinityLocal k) (PowerSeries.C (infinityCoordinate k))).desc
        (psIsColimit (infinityLocal k)) s =
      (psAffineProbe k (RatFunc k) (PowerSeries.C RatFunc.X⁻¹)).desc
        (psIsColimit (RatFunc k)) s := by
    rw [psAffineProbe_natural, PowerSeries.map_C]
    rfl
  have he := DFunLike.congr_fun (sectionsToLocal_natural _ _ _ e V h' h) r
  rw [← he, RingHom.comp_apply, PowerSeries.coeff_map]
  exact (PowerSeries.coeff n _ : infinityLocal k).property

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical

def coeffAlg (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    PowerSeries R →ₐ[k] R where
  toRingHom := PowerSeries.constantCoeff
  commutes' r := PowerSeries.constantCoeff_C _

theorem coeffAlg_map (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    (coeffAlg k R).comp (PowerSeries.mapAlgHom (Algebra.ofId k R)) =
      (Algebra.ofId k R).comp (coeffAlg k k) := by
  apply AlgHom.ext
  intro q
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap k R) q) =
    algebraMap k R (PowerSeries.constantCoeff q)
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

theorem coeffAlg_reduce_zero (k : Type u) [Field k] :
    (seriesQuotientZero k).toAlgHom.comp (seriesReduce k 0) = coeffAlg k k := rfl

def relativeZeroPoint (k R : Type u) [Field k] [CommRing R] [Algebra k R] (x : R) :
    Spec (.of R) ⟶ (directionalDiagram k).obj 0 :=
  relativeLinePoint k x ((Algebra.ofId k R).comp (seriesQuotientZero k).toAlgHom)

def relativeZeroReversePoint (k R : Type u) [Field k] [CommRing R] [Algebra k R] (x : R) :
    Spec (.of R) ⟶ (directionalDiagram k).obj 0 :=
  relativeLineReversePoint k x ((Algebra.ofId k R).comp (seriesQuotientZero k).toAlgHom)

theorem psDesc_closedPoint_of {k R : Type u} [Field k] [CommRing R]
    [IsLocalRing R] [Algebra k R] (s : Cocone (directionalDiagram k))
    (p : DirProbe k (psCocone R)) (g : Spec (.of R) ⟶ (directionalDiagram k).obj 0)
    (hg : Spec.map (CommRingCat.ofHom (coeffAlg k R).toRingHom) ≫ p.hom =
      g ≫ (directionalCocone k).ι.app 0) :
    p.desc (psIsColimit R) s (IsLocalRing.closedPoint _) =
      s.ι.app 0 (g (IsLocalRing.closedPoint R)) := by
  let v := psStageLift (coeffAlg k R).toRingHom 0 (by
    change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries R) ^ (0 + 1) = 0
    simp)
  have hv : Spec.map (CommRingCat.ofHom v) ≫ (psCocone R).ι.app 0 =
      Spec.map (CommRingCat.ofHom (coeffAlg k R).toRingHom) := by
    change Spec.map (CommRingCat.ofHom v) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) = _
    rw [← Spec.map_comp]
    rfl
  letI : IsClosedImmersion ((directionalCocone k).ι.app 0) := dirLeg_closed k 0
  have he : Spec.map (CommRingCat.ofHom v) ≫ p.stage 0 = g := by
    apply (cancel_mono ((directionalCocone k).ι.app 0)).mp
    erw [Category.assoc, p.fac, ← Category.assoc, hv, hg]
  have hq : Spec.map (CommRingCat.ofHom (coeffAlg k R).toRingHom) ≫ p.desc (psIsColimit R) s =
      g ≫ s.ι.app 0 := by
    erw [← hv, Category.assoc, p.desc_fac, ← Category.assoc, he]
  haveI : IsLocalHom (coeffAlg k R).toRingHom :=
    IsLocalHom.of_surjective _ (fun r => ⟨PowerSeries.C r, PowerSeries.constantCoeff_C r⟩)
  have hc : Spec.map (CommRingCat.ofHom (coeffAlg k R).toRingHom) (IsLocalRing.closedPoint R) =
      IsLocalRing.closedPoint (PowerSeries R) := IsLocalRing.comap_closedPoint _
  exact hc ▸ congrArg (fun f : Spec (.of R) ⟶ s.pt => f (IsLocalRing.closedPoint R)) hq

theorem psAffineDesc_closedPoint (k R : Type u) [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] (s : Cocone (directionalDiagram k)) (x : PowerSeries R) :
    (psAffineProbe k R x).desc (psIsColimit R) s (IsLocalRing.closedPoint _) =
      s.ι.app 0 (relativeZeroPoint k R (PowerSeries.constantCoeff x) (IsLocalRing.closedPoint R)) := by
  apply psDesc_closedPoint_of
  change Spec.map (CommRingCat.ofHom (coeffAlg k R).toRingHom) ≫
      relativeLinePoint k x (PowerSeries.mapAlgHom (Algebra.ofId k R)) =
      relativeLinePoint k (PowerSeries.constantCoeff x) _ ≫ relativeLineMap k (seriesReduce k 0)
  rw [relativeLinePoint_natural, relativeLinePoint_changeBase, coeffAlg_map]
  rfl

theorem relativeLineReversePoint_changeBase (k : Type u) [Field k]
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra k A] [Algebra k B] [Algebra k R] (x : R) (a : B →ₐ[k] R) (b : A →ₐ[k] B) :
    relativeLineReversePoint k x a ≫ relativeLineMap k b =
      relativeLineReversePoint k x (a.comp b) := by
  apply pullback.hom_ext
  · simp only [relativeLineReversePoint, relativeLineMap, Category.assoc, pullback.lift_fst]
  · simp only [relativeLineReversePoint, relativeLineMap, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, pullback.lift_snd, ← Spec.map_comp]
    rfl

theorem psReverseDesc_closedPoint (k R : Type u) [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] (s : Cocone (directionalDiagram k)) (x : PowerSeries R) :
    (psReverseProbe k R x).desc (psIsColimit R) s (IsLocalRing.closedPoint _) =
      s.ι.app 0 (relativeZeroReversePoint k R (PowerSeries.constantCoeff x) (IsLocalRing.closedPoint R)) := by
  apply psDesc_closedPoint_of
  change Spec.map (CommRingCat.ofHom (coeffAlg k R).toRingHom) ≫
      relativeLineReversePoint k x (PowerSeries.mapAlgHom (Algebra.ofId k R)) =
      relativeLineReversePoint k (PowerSeries.constantCoeff x) _ ≫ relativeLineMap k (seriesReduce k 0)
  rw [relativeLineReversePoint_natural, relativeLineReversePoint_changeBase, coeffAlg_map]
  rfl

def stageZeroChart (k : Type u) [Field k] :
    Spec (.of k[X]) ⟶ (directionalDiagram k).obj 0 :=
  relativeZeroReversePoint k k[X] Polynomial.X

theorem stageZeroChart_point (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (x : R) (p : PrimeSpectrum R) :
    relativeZeroReversePoint k R x p = stageZeroChart k
      (PrimeSpectrum.comap (Polynomial.aeval x : k[X] →ₐ[k] R).toRingHom p) := by
  change relativeZeroReversePoint k R x p =
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval x : k[X] →ₐ[k] R).toRingHom) ≫
      stageZeroChart k) p
  unfold stageZeroChart relativeZeroReversePoint
  erw [relativeLineReversePoint_natural, Polynomial.aeval_X]
  have he : (Algebra.ofId k R).comp (seriesQuotientZero k).toAlgHom =
      (Polynomial.aeval x).comp ((Algebra.ofId k k[X]).comp (seriesQuotientZero k).toAlgHom) :=
    AlgHom.ext fun a => ((Polynomial.aeval x).commutes _).symm
  erw [he]

theorem localPolynomial_center (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    PrimeSpectrum.comap (Polynomial.aeval
      (algebraMap k[X] (localPolynomialRing k v) Polynomial.X) :
      k[X] →ₐ[k] localPolynomialRing k v).toRingHom (IsLocalRing.closedPoint _) =
        ⟨v.asIdeal, v.isMaximal.isPrime⟩ := by
  have he : (Polynomial.aeval
      (algebraMap k[X] (localPolynomialRing k v) Polynomial.X) :
      k[X] →ₐ[k] localPolynomialRing k v).toRingHom =
        algebraMap k[X] (localPolynomialRing k v) := by
    apply Polynomial.ringHom_ext
    · intro b
      change Polynomial.aeval (algebraMap k[X] (localPolynomialRing k v) Polynomial.X) (Polynomial.C b) = _
      rw [Polynomial.aeval_C]
      exact IsScalarTower.algebraMap_apply k k[X] (localPolynomialRing k v) b
    · simp
  rw [he]
  apply PrimeSpectrum.ext
  exact IsLocalization.AtPrime.comap_maximalIdeal _ _

theorem genericReverse_center (k : Type u) [Field k] :
    PrimeSpectrum.comap (Polynomial.aeval (RatFunc.X : RatFunc k) :
      k[X] →ₐ[k] RatFunc k).toRingHom (IsLocalRing.closedPoint _) = ⊥ := by
  have he : (Polynomial.aeval (RatFunc.X : RatFunc k) : k[X] →ₐ[k] RatFunc k).toRingHom =
      algebraMap k[X] (RatFunc k) := by
    apply Polynomial.ringHom_ext
    · intro b
      change Polynomial.aeval (RatFunc.X : RatFunc k) (Polynomial.C b) = _
      rw [Polynomial.aeval_C]
      exact IsScalarTower.algebraMap_apply k k[X] (RatFunc k) b
    · simp [RatFunc.algebraMap_X]
  rw [he]
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap k[X] (RatFunc k)) (IsLocalRing.maximalIdeal _) = ⊥
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective k[X] (RatFunc k))]

theorem relativeZeroPoint_field (k : Type u) [Field k] (a : k) :
    relativeZeroPoint k k a (⊥ : PrimeSpectrum k) =
      (directionalZeroIso k).inv (projectiveLinePoint k a) := by
  let p := relativeZeroPoint k k a
  have hp : p ≫ (directionalZeroIso k).hom = algebraicPoint k a := by
    change relativeLinePoint k a (seriesQuotientZero k).toAlgHom ≫
      relativeLineMap k (seriesQuotientZero k).symm.toAlgHom ≫ pullback.fst _ _ = _
    rw [← Category.assoc, relativeLinePoint_changeBase]
    exact pullback.lift_fst _ _ _
  have he : p = algebraicPoint k a ≫ (directionalZeroIso k).inv := by
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change p (⊥ : PrimeSpectrum k) = _
  rw [he]
  change (directionalZeroIso k).inv (algebraicPoint k a (⊥ : PrimeSpectrum k)) = _
  rw [algebraicPoint_closedPoint]

theorem origin_center (k R : Type u) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R) :
    relativeZeroPoint k R x (IsLocalRing.closedPoint R) =
      (directionalZeroIso k).inv (projectiveLinePoint k 0) := by
  letI : Field (IsLocalRing.ResidueField R) := inferInstance
  let A := IsLocalRing.ResidueField R
  let φ : R →ₐ[k] A := IsScalarTower.toAlgHom k R A
  have hh : φ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hf : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ relativeZeroPoint k R x =
      Spec.map (CommRingCat.ofHom (Algebra.ofId k A).toRingHom) ≫ relativeZeroPoint k k 0 := by
    unfold relativeZeroPoint
    erw [relativeLinePoint_natural, relativeLinePoint_natural, hh, map_zero]
    have he : φ.comp ((Algebra.ofId k R).comp (seriesQuotientZero k).toAlgHom) =
        (Algebra.ofId k A).comp ((Algebra.ofId k k).comp (seriesQuotientZero k).toAlgHom) :=
      AlgHom.ext fun a => φ.commutes _
    erw [he]
  have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) (⊥ : PrimeSpectrum A) =
      IsLocalRing.closedPoint R := by
    change PrimeSpectrum.comap φ.toRingHom ⊥ = _
    apply PrimeSpectrum.ext
    exact Ideal.mk_ker
  have hk : (Spec.map (CommRingCat.ofHom (Algebra.ofId k A).toRingHom)) (⊥ : PrimeSpectrum A) =
      (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  have h := congrArg (fun f : Spec (.of A) ⟶ (directionalDiagram k).obj 0 => f (⊥ : PrimeSpectrum A)) hf
  change relativeZeroPoint k R x (Spec.map (CommRingCat.ofHom φ.toRingHom) (⊥ : PrimeSpectrum A)) =
    relativeZeroPoint k k 0 (Spec.map (CommRingCat.ofHom (Algebra.ofId k A).toRingHom) (⊥ : PrimeSpectrum A)) at h
  rw [hφ, hk] at h
  exact h.trans (relativeZeroPoint_field k 0)

theorem zeroReverse_rational (k : Type u) [Field k] (a : k) (ha : a ≠ 0) :
    relativeZeroReversePoint k k a⁻¹ (⊥ : PrimeSpectrum k) =
      (directionalZeroIso k).inv (projectiveLinePoint k a) := by
  let v : kˣ := (Units.mk0 a ha)⁻¹
  have e : relativeZeroReversePoint k k a⁻¹ = relativeZeroPoint k k a :=
    relativeLineReversePoint_unit k v _
  rw [e]
  exact relativeZeroPoint_field k a

theorem generic_stage_mem (k : Type u) [Field k] [Infinite k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (hV : ∃ x, s.ι.app 0 x ∈ V) :
    s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V := by
  obtain ⟨x,hx⟩ := hV
  let U := (directionalZeroIso k).inv ⁻¹ᵁ (s.ι.app 0 ⁻¹ᵁ V)
  have hU : (U : Set _).Nonempty := ⟨(directionalZeroIso k).hom x, by
    change s.ι.app 0 ((directionalZeroIso k).inv ((directionalZeroIso k).hom x)) ∈ V
    have he := congrArg (fun f : (directionalDiagram k).obj 0 ⟶ _ => f x)
      (directionalZeroIso k).hom_inv_id
    rwa [show (directionalZeroIso k).inv ((directionalZeroIso k).hom x) = x from he]⟩
  obtain ⟨a,b,ha,hb,hab,haU,hbU⟩ := projectiveLinePoint_in_open k U hU
  change s.ι.app 0 ((directionalZeroIso k).inv (projectiveLinePoint k a)) ∈ V at haU
  rw [← zeroReverse_rational k a ha, stageZeroChart_point] at haU
  exact ((PrimeSpectrum.le_iff_specializes ⊥ _).mp bot_le).mem_open
    ((stageZeroChart k ≫ s.ι.app 0) ⁻¹ᵁ V).2 haU

def genericDirectionalProbe (k : Type u) [Field k] : DirProbe k (psCocone (RatFunc k)) :=
  psAffineProbe k (RatFunc k) (PowerSeries.C RatFunc.X⁻¹)

theorem genericProbe_matches_reverse (k : Type u) [Field k] (s : Cocone (directionalDiagram k)) :
    (genericDirectionalProbe k).desc (psIsColimit (RatFunc k)) s =
      (psReverseProbe k (RatFunc k) (PowerSeries.C RatFunc.X)).desc (psIsColimit _) s :=
  (psProbes_compare k (RatFunc k)
    (Units.map PowerSeries.C.toMonoidHom (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) s).symm

theorem genericProbe_center (k : Type u) [Field k] (s : Cocone (directionalDiagram k)) :
    (genericDirectionalProbe k).desc (psIsColimit (RatFunc k)) s (IsLocalRing.closedPoint _) =
      s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) := by
  rw [genericProbe_matches_reverse, psReverseDesc_closedPoint, PowerSeries.constantCoeff_C,
    stageZeroChart_point, genericReverse_center]

def localDirectionalProbe (k : Type u) [Field k] (v : MaximalSpectrum k[X]) :
    DirProbe k (psCocone (localPolynomialRing k v)) :=
  psReverseProbe k (localPolynomialRing k v)
    (PowerSeries.C (algebraMap k[X] (localPolynomialRing k v) Polynomial.X))

theorem localProbe_center (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (s : Cocone (directionalDiagram k)) :
    (localDirectionalProbe k v).desc (psIsColimit _) s (IsLocalRing.closedPoint _) =
      s.ι.app 0 (stageZeroChart k ⟨v.asIdeal, v.isMaximal.isPrime⟩) := by
  rw [localDirectionalProbe, psReverseDesc_closedPoint, PowerSeries.constantCoeff_C,
    stageZeroChart_point, localPolynomial_center]

theorem localProbe_compare (k : Type u) [Field k] (v : MaximalSpectrum k[X])
    (s : Cocone (directionalDiagram k)) :
    Spec.map (CommRingCat.ofHom (PowerSeries.map (localRationalInclusion k v).toRingHom)) ≫
      (localDirectionalProbe k v).desc (psIsColimit _) s =
        (genericDirectionalProbe k).desc (psIsColimit _) s := by
  rw [localDirectionalProbe, psReverseProbe_natural, PowerSeries.map_C,
    genericProbe_matches_reverse]
  change (psReverseProbe k (RatFunc k) (PowerSeries.C (localRationalInclusion k v
    (algebraMap k[X] _ Polynomial.X)))).desc (psIsColimit _) s = _
  rw [localRationalInclusion_X]

theorem infinityCoordinate_mem_maximal (k : Type u) [Field k] :
    infinityCoordinate k ∈ IsLocalRing.maximalIdeal (infinityLocal k) := by
  rw [Valuation.mem_maximalIdeal_iff]
  change RatFunc.inftyValuation k ((RatFunc.X : RatFunc k)⁻¹) < 1
  rw [← one_div, RatFunc.inftyValuation.X_inv, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by norm_num)

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical WithZero

def specialPreimage (k : Type u) [Field k] (s : Cocone (directionalDiagram k)) (V : s.pt.Opens) :
    (Spec (.of k[X])).Opens :=
  (stageZeroChart k ≫ s.ι.app 0) ⁻¹ᵁ V

def genericSectionMap (k : Type u) [Field k] (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V) : Γ(V.toScheme, ⊤) →+* PowerSeries (RatFunc k) :=
  sectionsToLocal ((genericDirectionalProbe k).desc (psIsColimit _) s) V
    ((genericProbe_center k s).symm ▸ h)

theorem finiteExcludedCenters (k : Type u) [Field k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V) :
    {v : MaximalSpectrum k[X] | s.ι.app 0 (stageZeroChart k ⟨v.asIdeal,v.isMaximal.isPrime⟩) ∉ V}.Finite := by
  let U := specialPreimage k s V
  have hu : (⊥ : PrimeSpectrum k[X]) ∈ U := h
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hle⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := k[X])).exists_subset_of_mem_open hu U.2
  have hne : f ≠ 0 := fun he => by
    subst f
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hf (Ideal.zero_mem _)
  apply (finite_polynomial_maximals_containing k f hne).subset
  intro v hv
  by_contra hn
  exact hv (hle ((PrimeSpectrum.mem_basicOpen f ⟨v.asIdeal,v.isMaximal.isPrime⟩).mpr hn))

theorem goodCenter_section (k : Type u) [Field k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V)
    (v : MaximalSpectrum k[X])
    (hv : s.ι.app 0 (stageZeroChart k ⟨v.asIdeal,v.isMaximal.isPrime⟩) ∈ V)
    (r : Γ(V.toScheme, ⊤)) :
    genericSectionMap k s V h r ∈ locallyRegularSeries k v := by
  let d := (localDirectionalProbe k v).desc (psIsColimit _) s
  have hd : d (IsLocalRing.closedPoint _) ∈ V := (localProbe_center k v s).symm ▸ hv
  have hn := DFunLike.congr_fun
    (sectionsToLocal_natural _ _ _ (localProbe_compare k v s) V
      ((genericProbe_center k s).symm ▸ h) hd) r
  rw [genericSectionMap, ← hn]
  exact localSeries_mem k v _

theorem chosenBasicOpen (k : Type u) [Field k] (s : Cocone (directionalDiagram k))
    (V W : s.pt.Opens) (hW : IsAffineOpen W)
    (hV : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V)
    (hW' : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ W) :
    ∃ f : Γ(W.toScheme, ⊤),
      s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ Set.range ((W.toScheme.basicOpen f).ι ≫ W.ι) ∧
      Set.range ((W.toScheme.basicOpen f).ι ≫ W.ι) ⊆ Set.range V.ι := by
  let z : W.toScheme := ⟨s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])), hW'⟩
  letI : IsAffine W.toScheme := hW
  let U := W.ι ⁻¹ᵁ V
  have hz : z ∈ U := hV
  obtain ⟨_, ⟨_, ⟨f,rfl⟩,rfl⟩, hf, hle⟩ :=
    (isBasis_basicOpen W.toScheme).exists_subset_of_mem_open hz U.2
  refine ⟨f, ⟨⟨z,hf⟩,rfl⟩, ?_⟩
  rintro _ ⟨x,rfl⟩
  rw [Scheme.Opens.range_ι]
  exact hle x.property

theorem badCenter_section (k : Type u) [Field k] [Infinite k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V)
    (v : MaximalSpectrum k[X]) :
    ∃ Q : (PowerSeries k)[X], Q.Monic ∧ ∀ r : Γ(V.toScheme, ⊤),
      ∃ N : ℕ, rationalize k (Q ^ N) * genericSectionMap k s V h r ∈
        locallyRegularSeries k v := by
  let x := s.ι.app 0 (stageZeroChart k ⟨v.asIdeal,v.isMaximal.isPrime⟩)
  obtain ⟨W,hW,hxW,_⟩ := exists_isAffineOpen_mem_and_subset (X := s.pt) (U := ⊤) (x := x)
    (by simp)
  have hw := generic_stage_mem k s W ⟨_,hxW⟩
  obtain ⟨f,hf,hfV⟩ := chosenBasicOpen k s V W hW h hw
  let g := (genericDirectionalProbe k).desc (psIsColimit _) s
  let b := (localDirectionalProbe k v).desc (psIsColimit _) s
  let F := PowerSeries.map (localRationalInclusion k v).toRingHom
  have hg : g (IsLocalRing.closedPoint _) ∈ V := (genericProbe_center k s).symm ▸ h
  have hgw : g (IsLocalRing.closedPoint _) ∈ W := (genericProbe_center k s).symm ▸ hw
  have hbw : b (IsLocalRing.closedPoint _) ∈ W := (localProbe_center k v s).symm ▸ hxW
  let D := W.toScheme.basicOpen f
  let j := D.ι ≫ W.ι
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (D.ι ≫ W.ι))
  have hgj : Set.range g ⊆ Set.range j := by
    have hmem : g (IsLocalRing.closedPoint _) ∈ j.opensRange :=
      (genericProbe_center k s).symm ▸ hf
    rintro _ ⟨y,rfl⟩
    have ht := ((IsLocalRing.specializes_closedPoint y).map g.continuous).mem_open j.opensRange.2 hmem
    exact ht
  let d := IsOpenImmersion.lift j g hgj
  let a := IsOpenImmersion.lift V.ι j hfV
  have hdf : d ≫ j = g := IsOpenImmersion.lift_fac _ _ _
  have hf_nat : F.comp (sectionsToLocal b W hbw) = sectionsToLocal g W hgw :=
    sectionsToLocal_natural _ _ _ (localProbe_compare k v s) W hgw hbw
  let c := sectionsToLocal b W hbw f
  have hunit : IsUnit (sectionsToLocal g W hgw f) := by
    letI : IsAffine W.toScheme := hW
    let q := IsOpenImmersion.lift W.ι g (localSpec_range_in_open g W hgw)
    have hdq : d ≫ D.ι = q := by
      apply (cancel_mono W.ι).mp
      rw [Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    have he : sectionsToLocal g W hgw f =
        (d.appTop ≫ (Scheme.ΓSpecIso (.of (PowerSeries (RatFunc k)))).hom)
          (algebraMap Γ(W.toScheme, ⊤) Γ(D, ⊤) f) := by
      change (q.appTop ≫ _).hom f = (D.ι.appTop ≫ d.appTop ≫ _).hom f
      rw [← Scheme.Hom.comp_appTop_assoc, hdq]
    rw [he]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(D, ⊤)) f).map _
  have hc : PowerSeries.constantCoeff c ≠ 0 := by
    have ht : IsUnit (F c) := (DFunLike.congr_fun hf_nat f).symm ▸ hunit
    have hh := (PowerSeries.isUnit_iff_constantCoeff.mp ht).ne_zero
    intro hzero
    apply hh
    change PowerSeries.constantCoeff (PowerSeries.map (localRationalInclusion k v).toRingHom c) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hzero, map_zero]
  obtain ⟨p,hp,hi,hI⟩ := monic_maximal_generator k v
  obtain ⟨e,Q,hQ,_,_,q,hq⟩ := prime_algebraize_divisor k v p hp hi hI c hc
  refine ⟨Q,hQ,fun r => ?_⟩
  obtain ⟨z,N,hz⟩ := basicOpen_restriction_fraction g V W hW hg hgw f a
    (IsOpenImmersion.lift_fac _ _ _) d hdf r
  refine ⟨N,local_power_clears k v Q c (sectionsToLocal b W hbw z) q hq _ N ?_⟩
  change sectionsToLocal g V hg r * F (sectionsToLocal b W hbw f) ^ N =
    F (sectionsToLocal b W hbw z)
  simpa only [← RingHom.comp_apply, hf_nat] using hz

/- Work in the reversed coordinate, with the special origin at infinity.
The finitely many excluded closed points give a single product of
denominators. For each section, powers of these factors clear its poles,
and the bound at infinity bounds the degrees of all its coefficients. -/
theorem affineSections_algebraize (k : Type u) [Field k] [Infinite k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h₀ : s.ι.app 0 ((directionalZeroIso k).inv (projectiveLinePoint k 0)) ∈ V)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V) :
    ∃ (W : (PowerSeries k)[X]) (hu : IsUnit (reversedRationalize k W))
      (f : Γ(V.toScheme, ⊤) →+* Localization.Away W),
      W.coeff 0 = 1 ∧ (reverseChartMap k W hu).comp f = genericSectionMap k s V h := by
  let E := (finiteExcludedCenters k s V h).toFinset
  have hE (v : MaximalSpectrum k[X]) : v ∈ E ↔
      s.ι.app 0 (stageZeroChart k ⟨v.asIdeal,v.isMaximal.isPrime⟩) ∉ V :=
    Set.Finite.mem_toFinset _
  let g := genericSectionMap k s V h
  have hb (v : MaximalSpectrum k[X]) := badCenter_section k s V h v
  choose Q hQ hN using hb
  have he (r : Γ(V.toScheme, ⊤)) : ∀ v, ∃ N : ℕ, rationalize k (Q v ^ N) * g r ∈
      locallyRegularSeries k v := fun v => hN v r
  have hinfty : ((psAffineProbe k (infinityLocal k) (PowerSeries.C (infinityCoordinate k))).desc
      (psIsColimit (infinityLocal k)) s) (IsLocalRing.closedPoint _) ∈ V := by
    rw [psAffineDesc_closedPoint, PowerSeries.constantCoeff_C,
      origin_center k _ _ (infinityCoordinate_mem_maximal k)]
    exact h₀
  have hr (r : Γ(V.toScheme, ⊤)) : g r ∈ Set.range
      (reverseChartMap k (chartDenominator k E Q) (chartDenominator_isUnit k E Q (fun v _ => hQ v))) := by
    choose N hN' using he r
    apply algebraize_into_reverseChart k (g r) E Q N (fun v _ => hQ v)
    · exact infinityProbe_sections_bound k s V hinfty ((genericProbe_center k s).symm ▸ h) r
    · intro v hv
      exact goodCenter_section k s V h v (not_not.mp (fun hn => hv ((hE v).mpr hn))) r
    · exact fun v _ => hN' v
  exact ⟨chartDenominator k E Q, chartDenominator_isUnit k E Q (fun v _ => hQ v),
    algebraizeSectionsInReverseChart k g E Q (fun v _ => hQ v) hr,
    chartDenominator_coeff_zero k E Q (fun v _ => hQ v),
    algebraizeSectionsInReverseChart_comp k g E Q (fun v _ => hQ v) hr⟩

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical

def seriesPolyReduce (k : Type u) [Field k] (n : ℕ) :
    (PowerSeries k)[X] →+* (seriesQuotient k n)[X] :=
  (Polynomial.mapAlgHom (seriesReduce k n)).toRingHom

def finiteLineChart (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Spec (.of A[X]) ⟶ relativeLine k A :=
  relativeLinePolynomialPoint k (AlgHom.id k A[X])

theorem finiteLineChart_base (k A B : Type u) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) :
    finiteLineChart k B ≫ relativeLineMap k f =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f.toRingHom)) ≫ finiteLineChart k A := by
  change relativeLinePolynomialPoint k (AlgHom.id k B[X]) ≫ relativeLineMap k f =
    Spec.map (CommRingCat.ofHom (Polynomial.mapAlgHom f).toRingHom) ≫
      relativeLinePolynomialPoint k (AlgHom.id k A[X])
  rw [relativeLinePolynomialPoint_changeBase, relativeLinePolynomialPoint_comp,
    AlgHom.id_comp, AlgHom.comp_id]

def chartReduction (k : Type u) [Field k] (W : (PowerSeries k)[X]) (n : ℕ) :
    Localization.Away W →+* Localization.Away (seriesPolyReduce k n W) := by
  exact IsLocalization.Away.map (P := (seriesQuotient k n)[X]) _ _ (seriesPolyReduce k n) W

def chartStageInclusion (k : Type u) [Field k] (W : (PowerSeries k)[X]) (n : ℕ) :
    CommRingCat.of (seriesQuotient k n)[X] ⟶ CommRingCat.of (Localization.Away (seriesPolyReduce k n W)) :=
  CommRingCat.ofHom (algebraMap _ _)

theorem chartReduction_eval (k : Type u) [Field k] (W : (PowerSeries k)[X]) (n : ℕ)
    (x : (PowerSeries k)[X]) :
    chartReduction k W n (algebraMap (PowerSeries k)[X] (Localization.Away W) x) =
      chartStageInclusion k W n (seriesPolyReduce k n x) := by
  unfold chartReduction IsLocalization.Away.map chartStageInclusion
  exact IsLocalization.map_eq _ _

def chartStageMap (k : Type u) [Field k] (W : (PowerSeries k)[X]) (n : ℕ) :
    Spec (.of (Localization.Away (seriesPolyReduce k n W))) ⟶ (directionalDiagram k).obj n :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ finiteLineChart k (seriesQuotient k n)

def chartMap (k : Type u) [Field k] (W : (PowerSeries k)[X]) :
    Spec (.of (Localization.Away W)) ⟶ (directionalCocone k).pt :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ finiteLineChart k (PowerSeries k)

theorem chartStageMap_fac (k : Type u) [Field k] (W : (PowerSeries k)[X]) (n : ℕ) :
    chartStageMap k W n ≫ (directionalCocone k).ι.app n =
      Spec.map (CommRingCat.ofHom (chartReduction k W n)) ≫ chartMap k W := by
  change (_ ≫ finiteLineChart k (seriesQuotient k n)) ≫ relativeLineMap k (seriesReduce k n) =
    _ ≫ _ ≫ finiteLineChart k (PowerSeries k)
  rw [Category.assoc, finiteLineChart_base, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (chartReduction_eval k W n x).symm

def genericPolyMap (k : Type u) [Field k] (n : ℕ) :
    (seriesQuotient k n)[X] →+* psStage (RatFunc k) n :=
  let f := PowerSeries.map (algebraMap k (RatFunc k))
  let q := Ideal.Quotient.mk (psIdeal (RatFunc k) ^ (n+1))
  Polynomial.eval₂RingHom
    (psStageLift (q.comp f) n (psStage_nilpotent_of_dvd f (by rw [PowerSeries.map_X]) n))
    (q (PowerSeries.C RatFunc.X⁻¹))

theorem genericPolyMap_comp (k : Type u) [Field k] (n : ℕ) :
    (genericPolyMap k n).comp (seriesPolyReduce k n) =
      (Ideal.Quotient.mk (psIdeal (RatFunc k) ^ (n+1))).comp (reversedRationalize k) := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, show seriesPolyReduce k n (Polynomial.C r) =
      Polynomial.C (seriesReduce k n r) from Polynomial.map_C _]
    simp only [genericPolyMap, RingHom.comp_apply, reversedRationalize,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    erw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · simp [genericPolyMap, reversedRationalize, seriesPolyReduce]
    erw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem rationalize_coeff (k : Type u) [Field k] (n : ℕ) (p : (PowerSeries k)[X]) :
    PowerSeries.coeff n (rationalize k p) =
      algebraMap k[X] (RatFunc k) (PowerSeries.coeff n (polynomialToSeries k p)) := by
  simp [rationalize]

theorem genericPolyMap_injective (k : Type u) [Field k] (n : ℕ) :
    Function.Injective (genericPolyMap k n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective (seriesReduce k n).toRingHom
    Ideal.Quotient.mk_surjective p
  change ((genericPolyMap k n).comp (seriesPolyReduce k n)) q = 0 at hp
  rw [genericPolyMap_comp, RingHom.comp_apply, ← map_zero (Ideal.Quotient.mk
    (psIdeal (RatFunc k) ^ (n+1))), psStage_mk_eq] at hp
  have hq (i : ℕ) (hi : i ≤ n) : PowerSeries.coeff i (rationalize k q.reverse) = 0 := by
    have h := congrArg (PowerSeries.coeff i)
      (reversedRationalize_reflect k q.natDegree q.reverse (Polynomial.reverse_natDegree_le q))
    have hrev : q.reverse.reflect q.natDegree = q :=
      Polynomial.reflect_reflect
    rw [hrev] at h
    rw [← h, ← map_pow PowerSeries.C, PowerSeries.coeff_mul_C, hp i hi]
    simp
  have hz : Polynomial.map (seriesReduce k n).toRingHom q.reverse = 0 := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    change Ideal.Quotient.mk (psIdeal k ^ (n + 1)) _ = 0
    rw [← map_zero (Ideal.Quotient.mk (psIdeal k ^ (n+1))), psStage_mk_eq]
    intro a ha
    rw [map_zero, ← coeff_polynomialToSeries]
    have h := hq a ha
    rw [rationalize_coeff, ← map_zero (algebraMap k[X] (RatFunc k))] at h
    rw [(IsFractionRing.injective k[X] (RatFunc k)) h, Polynomial.coeff_zero]
  have hf : (q.reverse.map (seriesReduce k n).toRingHom).reflect q.natDegree =
      Polynomial.map (seriesReduce k n).toRingHom q := by
    rw [Polynomial.reflect_map]
    congr 1
    exact Polynomial.reflect_reflect
  rw [hz, Polynomial.reflect_zero] at hf
  exact hf.symm

def genericChartStageMap (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : IsUnit (reversedRationalize k W)) (n : ℕ) :
    Localization.Away (seriesPolyReduce k n W) →+* psStage (RatFunc k) n :=
  IsLocalization.Away.lift (g := genericPolyMap k n) (seriesPolyReduce k n W) (show IsUnit ((genericPolyMap k n) (seriesPolyReduce k n W)) from by
    change IsUnit (((genericPolyMap k n).comp (seriesPolyReduce k n)) W)
    rw [genericPolyMap_comp]
    exact hW.map (Ideal.Quotient.mk _))

theorem genericChartStageMap_comp (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : IsUnit (reversedRationalize k W)) (n : ℕ) :
    (genericChartStageMap k W hW n).comp (chartReduction k W n) =
      (Ideal.Quotient.mk (psIdeal (RatFunc k) ^ (n+1))).comp (reverseChartMap k W hW) := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers W)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  rw [chartReduction_eval, chartStageInclusion, CommRingCat.ofHom_apply, genericChartStageMap, IsLocalization.Away.lift_eq,
    reverseChartMap, IsLocalization.Away.lift_eq, ← RingHom.comp_apply, genericPolyMap_comp,
    RingHom.comp_apply]

theorem genericChartStageMap_injective (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : IsUnit (reversedRationalize k W)) (n : ℕ) :
    Function.Injective (genericChartStageMap k W hW n) := by
  let G := genericChartStageMap k W hW n
  let w := seriesPolyReduce k n W
  apply (injective_iff_map_eq_zero G).mpr
  intro a ha
  obtain ⟨m,p,hp⟩ := IsLocalization.Away.surj w a
  have h := congrArg G hp
  rw [map_mul, ha, zero_mul] at h
  change 0 = genericChartStageMap k W hW n (algebraMap _ _ p) at h
  rw [genericChartStageMap, IsLocalization.Away.lift_eq, ← map_zero (genericPolyMap k n)] at h
  rw [(genericPolyMap_injective k n) h.symm, map_zero] at hp
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w) w).pow m).mul_right_cancel
    (hp.trans (zero_mul _).symm)

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical

theorem genericChartMap_fac (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hu : IsUnit (reversedRationalize k W)) :
    Spec.map (CommRingCat.ofHom (reverseChartMap k W hu)) ≫ chartMap k W =
      (genericDirectionalProbe k).hom := by
  change _ ≫ _ ≫ relativeLinePolynomialPoint k (AlgHom.id k (PowerSeries k)[X]) =
    relativeLinePoint k (PowerSeries.C RatFunc.X⁻¹) (PowerSeries.mapAlgHom (Algebra.ofId k (RatFunc k)))
  rw [← Spec.map_comp_assoc]
  let f : (PowerSeries k)[X] →ₐ[k] PowerSeries (RatFunc k) :=
    { toRingHom := reversedRationalize k
      commutes' := by
        intro a
        rw [IsScalarTower.algebraMap_apply k (PowerSeries k)]
        simp [reversedRationalize, Polynomial.algebraMap_eq, PowerSeries.algebraMap_apply,
          IsScalarTower.algebraMap_apply k (RatFunc k)] }
  have he : CommRingCat.ofHom (algebraMap (PowerSeries k)[X] (Localization.Away W)) ≫
      CommRingCat.ofHom (reverseChartMap k W hu) = CommRingCat.ofHom f.toRingHom :=
    CommRingCat.hom_ext (IsLocalization.Away.lift_comp W hu)
  rw [he, relativeLinePolynomialPoint_comp, AlgHom.comp_id]
  unfold relativeLinePolynomialPoint
  congr 1
  · simp [f, reversedRationalize]
  · ext a
    simp [f, reversedRationalize, PowerSeries.mapAlgHom_apply]
set_option maxHeartbeats 450000 in
theorem genericChartStageMap_fac (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hu : IsUnit (reversedRationalize k W)) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (genericChartStageMap k W hu n)) ≫ chartStageMap k W n =
      (genericDirectionalProbe k).stage n := by
  letI := dirLeg_closed k n
  apply (cancel_mono ((directionalCocone k).ι.app n)).mp
  erw [Category.assoc, chartStageMap_fac, (genericDirectionalProbe k).fac,
    ← Spec.map_comp_assoc]
  have he : CommRingCat.ofHom (chartReduction k W n) ≫ CommRingCat.ofHom (genericChartStageMap k W hu n) =
      CommRingCat.ofHom (reverseChartMap k W hu) ≫
        CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal (RatFunc k) ^ (n+1))) :=
    CommRingCat.hom_ext (genericChartStageMap_comp k W hu n)
  erw [he, Spec.map_comp, Category.assoc]
  exact congrArg ((psCocone (RatFunc k)).ι.app n ≫ ·) (genericChartMap_fac k W hu)

def affineFromRing {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (f : Γ(X, ⊤) →+* R) : Spec (.of R) ⟶ X :=
  Spec.map (CommRingCat.ofHom f) ≫ inv X.toSpecΓ

theorem affineFromRing_natural {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}} [IsAffine X]
    (f : Γ(X, ⊤) →+* R) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom g) ≫ affineFromRing f = affineFromRing (g.comp f) := by
  rw [affineFromRing, affineFromRing, ← Spec.map_comp_assoc]
  rfl

theorem affineFromRing_appTop {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (f : Spec (.of R) ⟶ X) : affineFromRing ((f.appTop ≫ (Scheme.ΓSpecIso _).hom).hom) = f := by
  apply (cancel_mono X.toSpecΓ).mp
  rw [affineFromRing, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  rfl

theorem spec_map_cancel_affine {R S : Type u} [CommRing R] [CommRing S]
    {X : Scheme.{u}} [IsAffine X] (a : R →+* S) (ha : Function.Injective a)
    (f g : Spec (.of R) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom a) ≫ f = Spec.map (CommRingCat.ofHom a) ≫ g) : f = g := by
  let b := (f.appTop ≫ (Scheme.ΓSpecIso _).hom).hom
  let c := (g.appTop ≫ (Scheme.ΓSpecIso _).hom).hom
  have he : f = affineFromRing b := (affineFromRing_appTop f).symm
  have hg : g = affineFromRing c := (affineFromRing_appTop g).symm
  rw [he, hg] at h ⊢
  rw [affineFromRing_natural, affineFromRing_natural] at h
  have hh : a.comp b = a.comp c := by
    exact congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono (inv X.toSpecΓ)).mp h))
  congr 1
  ext x
  exact ha (DFunLike.congr_fun hh x)
set_option maxHeartbeats 450000 in
theorem affineCoconeStage (k : Type u) [Field k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens) (hV : IsAffine V.toScheme)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V)
    (W : (PowerSeries k)[X]) (hu : IsUnit (reversedRationalize k W))
    (f : Γ(V.toScheme, ⊤) →+* Localization.Away W)
    (hf : (reverseChartMap k W hu).comp f = genericSectionMap k s V h) (n : ℕ)
    (hn : Set.range (chartStageMap k W n ≫ s.ι.app n) ⊆ Set.range V.ι) :
    Spec.map (CommRingCat.ofHom (chartReduction k W n)) ≫
      (@affineFromRing _ _ _ hV f ≫ V.ι) = chartStageMap k W n ≫ s.ι.app n := by
  letI : IsAffine V.toScheme := hV
  let p := genericDirectionalProbe k
  let q := IsOpenImmersion.lift V.ι (chartStageMap k W n ≫ s.ι.app n) hn
  rw [← IsOpenImmersion.lift_fac V.ι (chartStageMap k W n ≫ s.ι.app n) hn, ← Category.assoc]
  rw [cancel_mono V.ι]
  apply spec_map_cancel_affine _ (genericChartStageMap_injective k W hu n)
  rw [← Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom (chartReduction k W n) ≫ CommRingCat.ofHom (genericChartStageMap k W hu n) =
      CommRingCat.ofHom (reverseChartMap k W hu) ≫
        CommRingCat.ofHom (Ideal.Quotient.mk (psIdeal (RatFunc k) ^ (n+1))) :=
    CommRingCat.hom_ext (genericChartStageMap_comp k W hu n)
  rw [he, Spec.map_comp, Category.assoc, affineFromRing_natural, hf]
  let d := (genericDirectionalProbe k).desc (psIsColimit _) s
  let dl := IsOpenImmersion.lift V.ι d
    (localSpec_range_in_open d V ((genericProbe_center k s).symm ▸ h))
  change (psCocone (RatFunc k)).ι.app n ≫
      affineFromRing ((dl.appTop ≫ (Scheme.ΓSpecIso _).hom).hom) = _
  rw [affineFromRing_appTop]
  apply (cancel_mono V.ι).mp
  let u := (psCocone (RatFunc k)).ι.app n
  let t : (psDiagram (RatFunc k) ⋙ Scheme.Spec).obj n ⟶
      Spec (.of (Localization.Away (seriesPolyReduce k n W))) :=
    Spec.map (CommRingCat.ofHom (genericChartStageMap k W hu n))
  have hdl : dl ≫ V.ι = d := IsOpenImmersion.lift_fac _ _ _
  have hq : q ≫ V.ι = chartStageMap k W n ≫ s.ι.app n := IsOpenImmersion.lift_fac _ _ _
  calc
    (u ≫ dl) ≫ V.ι = u ≫ d :=
      (Category.assoc _ _ _).trans (congrArg (u ≫ ·) hdl)
    _ = p.stage n ≫ s.ι.app n := p.desc_fac (psIsColimit _) s n
    _ = (t ≫ chartStageMap k W n) ≫ s.ι.app n :=
      congrArg (· ≫ s.ι.app n) (genericChartStageMap_fac k W hu n).symm
    _ = t ≫ q ≫ V.ι :=
      (Category.assoc _ _ _).trans (congrArg (t ≫ ·) hq.symm)
    _ = (t ≫ q) ≫ V.ι := (Category.assoc _ _ _).symm

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical

def stageZeroEval (k : Type u) [Field k] (a : k) :
    (seriesQuotient k 0)[X] →ₐ[k] k where
  toRingHom := Polynomial.eval₂RingHom (seriesQuotientZero k).toRingEquiv.toRingHom a
  commutes' t := by
    rw [IsScalarTower.algebraMap_eq k (seriesQuotient k 0) (seriesQuotient k 0)[X]]
    change Polynomial.eval₂ _ a (Polynomial.C (algebraMap k (seriesQuotient k 0) t)) = _
    rw [Polynomial.eval₂_C]
    exact (seriesQuotientZero k).commutes t

theorem stageZeroEval_comp (k : Type u) [Field k] (a : k) :
    (stageZeroEval k a).toRingHom.comp (seriesPolyReduce k 0) = closedEvaluation k a := by
  apply Polynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply, show seriesPolyReduce k 0 (Polynomial.C x) =
      Polynomial.C (seriesReduce k 0 x) from Polynomial.map_C _]
    change Polynomial.eval₂ _ a (Polynomial.C _) = Polynomial.eval₂ _ a (Polynomial.C x)
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
    rfl
  · simp [stageZeroEval, closedEvaluation, seriesPolyReduce]

theorem stageZeroEval_point (k : Type u) [Field k] (a : k) :
    relativeLinePolynomialPoint k (stageZeroEval k a) (⊥ : PrimeSpectrum k) =
      (directionalZeroIso k).inv (projectiveLinePoint k a) := by
  letI := dirLeg_closed k 0
  apply ((directionalCocone k).ι.app 0).isClosedEmbedding.injective
  have hE : relativeLinePolynomialPoint k (stageZeroEval k a) ≫ (directionalCocone k).ι.app 0 =
      relativeLinePolynomialPoint k (closedEvaluationAlg k a) := by
    change relativeLinePolynomialPoint k _ ≫ relativeLineMap k (seriesReduce k 0) = _
    rw [relativeLinePolynomialPoint_changeBase]
    apply congrArg (relativeLinePolynomialPoint k)
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (stageZeroEval_comp k a) x
  exact (congrArg (fun g : Spec (.of k) ⟶ _ => g (⊥ : PrimeSpectrum k)) hE).trans
    (closedEvaluation_closedPoint k a)

abbrev stageZeroReduce (k : Type u) [Field k] (n : ℕ) :
    (seriesQuotient k n)[X] →+* (seriesQuotient k 0)[X] :=
  Polynomial.mapRingHom (seriesChange k (Nat.zero_le n)).toRingHom

theorem stageZeroReduce_comp (k : Type u) [Field k] (n : ℕ) :
    (stageZeroReduce k n).comp (seriesPolyReduce k n) = seriesPolyReduce k 0 := by
  change (Polynomial.mapRingHom _).comp (Polynomial.mapRingHom _) = Polynomial.mapRingHom _
  rw [Polynomial.mapRingHom_comp]
  rfl

theorem stageZeroReduce_surjective (k : Type u) [Field k] (n : ℕ) :
    Function.Surjective (PrimeSpectrum.comap (R := (seriesQuotient k n)[X])
      (S := (seriesQuotient k 0)[X]) (stageZeroReduce k n)) := by
  let i := (seriesChange k (Nat.zero_le n)).toRingHom
  have hi : Function.Surjective i := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨seriesReduce k n a, rfl⟩
  have hs : Function.Surjective (stageZeroReduce k n) := Polynomial.map_surjective i hi
  rw [← Set.range_eq_univ]
  refine (range_comap_of_surjective (R := (seriesQuotient k n)[X]) (seriesQuotient k 0)[X]
    (stageZeroReduce k n) hs).trans ?_
  apply Set.eq_univ_of_forall
  intro x
  rw [PrimeSpectrum.mem_zeroLocus, stageZeroReduce, Polynomial.ker_mapRingHom]
  change _ ≤ x.asIdeal
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hm : a ∈ seriesIdeal k := by
    change Ideal.Quotient.mk (seriesIdeal k ^ (0 + 1)) a = 0 at hy
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  have hz : (seriesReduce k n a) ^ (n + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm _)
  have hh : (Polynomial.C (seriesReduce k n a)) ^ (n + 1) ∈ x.asIdeal := by
    rw [← map_pow, hz, map_zero]
    exact Ideal.zero_mem _
  exact x.isPrime.mem_of_pow_mem _ hh

theorem chartStageMap_range (k : Type u) [Field k] (s : Cocone (directionalDiagram k))
    (V : s.pt.Opens) (W : (PowerSeries k)[X])
    (h : ∀ x : PrimeSpectrum (seriesQuotient k 0)[X], seriesPolyReduce k 0 W ∉ x.asIdeal →
      s.ι.app 0 (finiteLineChart k (seriesQuotient k 0) x) ∈ V) (n : ℕ) :
    Set.range (chartStageMap k W n ≫ s.ι.app n) ⊆ Set.range V.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  let y := (Spec.map (CommRingCat.ofHom
    (algebraMap (seriesQuotient k n)[X] (Localization.Away (seriesPolyReduce k n W))))) x
  obtain ⟨z,hz⟩ := stageZeroReduce_surjective k n y
  have hY : seriesPolyReduce k n W ∉ y.asIdeal := by
    change algebraMap (seriesQuotient k n)[X] _ (seriesPolyReduce k n W) ∉ x.asIdeal
    exact fun hc => x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hc
      (IsLocalization.Away.algebraMap_isUnit (seriesPolyReduce k n W)))
  have hZ : seriesPolyReduce k 0 W ∉ z.asIdeal := by
    intro hm
    apply hY
    rw [← hz]
    change (stageZeroReduce k n) (seriesPolyReduce k n W) ∈ z.asIdeal
    rw [← RingHom.comp_apply, stageZeroReduce_comp]
    exact hm
  have he : finiteLineChart k (seriesQuotient k n) y =
      (directionalDiagram k).map (homOfLE (Nat.zero_le n)) (finiteLineChart k (seriesQuotient k 0) z) := by
    rw [← hz]
    exact congrArg (fun q : Spec (.of (seriesQuotient k 0)[X]) ⟶ _ => q z)
      (finiteLineChart_base k _ _ (seriesChange k (Nat.zero_le n))).symm
  have hs := congrArg (fun q : (directionalDiagram k).obj 0 ⟶ s.pt =>
    q (finiteLineChart k (seriesQuotient k 0) z)) (s.w (homOfLE (Nat.zero_le n)))
  change s.ι.app n (finiteLineChart k (seriesQuotient k n) y) ∈ V
  rw [he, show s.ι.app n ((directionalDiagram k).map (homOfLE (Nat.zero_le n))
    (finiteLineChart k (seriesQuotient k 0) z)) =
      s.ι.app 0 (finiteLineChart k (seriesQuotient k 0) z) from hs]
  exact h z hZ

/- Shrink once more using a principal neighborhood on the special line.
The same choice works at every stage because reduction to stage zero
induces a surjection on spectra. -/
theorem refineAffineSections (k : Type u) [Field k] [Infinite k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens)
    (h₀ : s.ι.app 0 ((directionalZeroIso k).inv (projectiveLinePoint k 0)) ∈ V)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V) :
    ∃ (W : (PowerSeries k)[X]) (hu : IsUnit (reversedRationalize k W))
      (f : Γ(V.toScheme, ⊤) →+* Localization.Away W),
      closedEvaluation k 0 W ≠ 0 ∧ (reverseChartMap k W hu).comp f = genericSectionMap k s V h ∧
      ∀ n, Set.range (chartStageMap k W n ≫ s.ι.app n) ⊆ Set.range V.ι := by
  obtain ⟨W,hW,f,hW₀,hf⟩ := affineSections_algebraize k s V h₀ h
  let F : CommRingCat.of (seriesQuotient k 0)[X] ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (stageZeroEval k 0).toRingHom
  let o := Spec.map F (⊥ : PrimeSpectrum k)
  let U := (finiteLineChart k (seriesQuotient k 0) ≫ s.ι.app 0) ⁻¹ᵁ V
  have ho : o ∈ U := by
    change s.ι.app 0 (finiteLineChart k (seriesQuotient k 0) o) ∈ V
    have he : finiteLineChart k (seriesQuotient k 0) o =
        (directionalZeroIso k).inv (projectiveLinePoint k 0) := by
      have hv : Spec.map F ≫
          finiteLineChart k (seriesQuotient k 0) = relativeLinePolynomialPoint k (stageZeroEval k 0) := by
        unfold F
        rw [finiteLineChart, relativeLinePolynomialPoint_comp, AlgHom.comp_id]
      exact (congrArg (fun g : Spec (.of k) ⟶ _ => g (⊥ : PrimeSpectrum k)) hv).trans
        (stageZeroEval_point k 0)
    rw [he]
    exact h₀
  obtain ⟨_,⟨_,⟨H,rfl⟩,rfl⟩,hH,hHU⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := (seriesQuotient k 0)[X])).exists_subset_of_mem_open ho U.2
  obtain ⟨P,hP⟩ := Polynomial.map_surjective (seriesReduce k 0).toRingHom Ideal.Quotient.mk_surjective H
  have hp : closedEvaluation k 0 P ≠ 0 := by
    intro hc
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hH
    rw [← hP]
    change (stageZeroEval k 0).toRingHom (seriesPolyReduce k 0 P) ∈ (⊥ : Ideal k)
    rw [← RingHom.comp_apply, stageZeroEval_comp, hc]
    exact Ideal.zero_mem _
  have hWP : closedEvaluation k 0 (W * P) ≠ 0 := by
    rw [map_mul]
    apply mul_ne_zero _ hp
    simp [closedEvaluation, Polynomial.eval₂_at_zero, hW₀]
  have hu : IsUnit (reversedRationalize k (W * P)) := by
    rw [map_mul]
    refine hW.mul (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have h := genericPolyMap_comp k 0
    have hz' : (genericPolyMap k 0) (seriesPolyReduce k 0 P) = 0 := by
      rw [← RingHom.comp_apply, h, RingHom.comp_apply]
      rw [← map_zero (Ideal.Quotient.mk (psIdeal (RatFunc k) ^ (0+1))), psStage_mk_eq]
      intro i hi
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hz
    have hP' := (genericPolyMap_injective k 0) (hz'.trans (map_zero _).symm)
    change seriesPolyReduce k 0 P = H at hP
    rw [hP] at hP'
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hH (hP'.symm ▸ Ideal.zero_mem _)
  let g : Localization.Away W →+* Localization.Away (W * P) :=
    IsLocalization.Away.awayToAwayRight W P
  have hg : (reverseChartMap k (W * P) hu).comp g = reverseChartMap k W hW := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers W)
    apply RingHom.ext
    intro x
    change reverseChartMap k (W * P) hu (g (algebraMap _ _ x)) = reverseChartMap k W hW (algebraMap _ _ x)
    unfold g
    rw [IsLocalization.Away.awayToAwayRight_eq, reverseChartMap, reverseChartMap,
      IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  refine ⟨W * P,hu,g.comp f,hWP,by rw [← RingHom.comp_assoc,hg,hf],fun n => ?_⟩
  apply chartStageMap_range k s V (W * P) _ n
  intro x hx
  apply hHU
  apply (PrimeSpectrum.mem_basicOpen H x).mpr
  intro hm
  apply hx
  rw [map_mul, show seriesPolyReduce k 0 P = H from hP]
  exact x.asIdeal.mul_mem_left _ hm

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical

theorem affineChart_commutes (k : Type u) [Field k]
    {R A : Type u} [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]
    (f : A[X] →ₐ[k] R) (W : A[X]) (h : IsUnit (f W)) :
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away W)
      (g := f.toRingHom) W h)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A[X] (Localization.Away W))) ≫ finiteLineChart k A =
      relativeLinePolynomialPoint k f := by
  rw [← Spec.map_comp_assoc]
  have hh : CommRingCat.ofHom (algebraMap A[X] (Localization.Away W)) ≫
      CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away W) W h) =
      CommRingCat.ofHom f.toRingHom := CommRingCat.hom_ext (IsLocalization.Away.lift_comp W h)
  rw [hh, finiteLineChart, relativeLinePolynomialPoint_comp, AlgHom.comp_id]

theorem isDominant_spec_injective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
  apply isDominant_of_of_appTop_injective
  suffices hh : Function.Injective ((Spec.map (CommRingCat.ofHom f)).appTop ≫ (Scheme.ΓSpecIso _).hom) from
    Function.Injective.of_comp hh
  rw [Scheme.ΓSpecIso_naturality]
  exact hf.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1

theorem affineExtension_to_plane (k : Type u) [Field k] (s : Cocone (directionalDiagram k))
    (V : s.pt.Opens) (hV : IsAffine V.toScheme)
    (h : s.ι.app 0 (stageZeroChart k (⊥ : PrimeSpectrum k[X])) ∈ V)
    (W : (PowerSeries k)[X]) (hu : IsUnit (reversedRationalize k W))
    (f : Γ(V.toScheme, ⊤) →+* Localization.Away W)
    (hf : (reverseChartMap k W hu).comp f = genericSectionMap k s V h)
    (Y : Scheme.{u}) [Y.IsSeparated] (g : s.pt ⟶ Y) (p : (directionalCocone k).pt ⟶ Y)
    (hg : ∀ n, s.ι.app n ≫ g = (directionalCocone k).ι.app n ≫ p) :
    @affineFromRing _ _ _ hV f ≫ V.ι ≫ g = chartMap k W ≫ p := by
  let F := reverseChartMap k W hu
  have hF := reverseChartMap_injective k W hu
  letI : IsReduced (Spec (.of (Localization.Away W))) := by
    letI : _root_.IsReduced (Localization.Away W) := isReduced_of_injective F hF
    infer_instance
  letI := isDominant_spec_injective F hF
  apply ext_of_isDominant (Spec.map (CommRingCat.ofHom F))
  letI : IsAffine V.toScheme := hV
  rw [← Category.assoc, affineFromRing_natural, hf, ← Category.assoc
    (Spec.map (CommRingCat.ofHom F)), genericChartMap_fac]
  let d := (genericDirectionalProbe k).desc (psIsColimit _) s
  let dl := IsOpenImmersion.lift V.ι d
    (localSpec_range_in_open d V ((genericProbe_center k s).symm ▸ h))
  change affineFromRing ((dl.appTop ≫ (Scheme.ΓSpecIso _).hom).hom) ≫ V.ι ≫ g =
    (genericDirectionalProbe k).hom ≫ p
  rw [affineFromRing_appTop, ← Category.assoc, IsOpenImmersion.lift_fac]
  apply (psIsColimit (RatFunc k)).hom_ext
  intro n
  rw [← Category.assoc, ← Category.assoc, (genericDirectionalProbe k).desc_fac,
    Category.assoc, hg, ← Category.assoc, (genericDirectionalProbe k).fac]

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial TensorProduct Classical

theorem commonChart_unit (k : Type u) [Field k]
    (W : (PowerSeries k)[X]) (hW : closedEvaluation k 0 W ≠ 0)
    (f : (PowerSeries k)[X] →+* branchRing k)
    (h : (PowerSeries.constantCoeff.comp PowerSeries.constantCoeff).comp
      ((powerSeriesTensor k).toRingHom.comp f) = closedEvaluation k 0) :
    IsUnit (powerSeriesTensor k (f W)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  exact (DFunLike.congr_fun h W).symm ▸ hW

theorem tensor_constant_map (k : Type u) [Field k] (a : PowerSeries k) :
    PowerSeries.constantCoeff (PowerSeries.constantCoeff ((PowerSeries.mapAlgHom
      (Algebra.ofId k (PowerSeries k))) a)) = PowerSeries.constantCoeff a := by
  rw [PowerSeries.mapAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply
    (PowerSeries.map _ _), PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.constantCoeff_C _

theorem commonChart_first (k : Type u) [Field k] :
    (PowerSeries.constantCoeff.comp PowerSeries.constantCoeff).comp
      ((powerSeriesTensor k).toRingHom.comp (orderedFirst k)) = closedEvaluation k 0 := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [orderedFirst, closedEvaluation, powerSeriesTensor,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
      tensor_constant_map]
  · simp [orderedFirst, closedEvaluation, powerSeriesTensor, Algebra.TensorProduct.lift_tmul,
      tensor_constant_map]

theorem commonChart_second (k : Type u) [Field k] :
    (PowerSeries.constantCoeff.comp PowerSeries.constantCoeff).comp
      ((powerSeriesTensor k).toRingHom.comp (orderedSecond k)) = closedEvaluation k 0 := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [orderedSecond, closedEvaluation, powerSeriesTensor, Algebra.TensorProduct.lift_tmul,
      tensor_constant_map]
  · simp [orderedSecond, closedEvaluation, powerSeriesTensor, Algebra.TensorProduct.lift_tmul,
      tensor_constant_map]

/- Invert both copies of W to compare the two possible orders of the
roots on one scheme. Both denominators become units at the formal origin. -/
abbrev commonDenominator (k : Type u) [Field k] (W : (PowerSeries k)[X]) :=
  orderedFirst k W * orderedSecond k W

abbrev commonChartRing (k : Type u) [Field k] (W : (PowerSeries k)[X]) :=
  Localization.Away (commonDenominator k W)

def commonChartDominant (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : closedEvaluation k 0 W ≠ 0) :
    commonChartRing k W →+* PowerSeries (PowerSeries k) :=
  IsLocalization.Away.lift (S := commonChartRing k W) (g := (powerSeriesTensor k).toRingHom)
    (commonDenominator k W) (by
    change IsUnit (powerSeriesTensor k (orderedFirst k W * orderedSecond k W))
    rw [map_mul]
    exact (commonChart_unit k W hW _ (commonChart_first k)).mul
      (commonChart_unit k W hW _ (commonChart_second k)))

theorem commonChartDominant_injective (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : closedEvaluation k 0 W ≠ 0) : Function.Injective (commonChartDominant k W hW) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (commonDenominator k W) a
  have hf := congrArg (commonChartDominant k W hW) hb
  rw [map_mul, ha, zero_mul, commonChartDominant, IsLocalization.Away.lift_eq] at hf
  have h := (powerSeriesTensor_injective k) (hf.symm.trans (map_zero _).symm)
  rw [h, map_zero] at hb
  exact IsUnit.mul_right_cancel ((IsLocalization.Away.algebraMap_isUnit
    (S := commonChartRing k W) (commonDenominator k W)).pow n) (hb.trans (zero_mul _).symm)

theorem commonChart_coord_unit (k : Type u) [Field k] (W : (PowerSeries k)[X]) :
    IsUnit (algebraMap (branchRing k) (commonChartRing k W) (orderedFirst k W)) ∧
    IsUnit (algebraMap (branchRing k) (commonChartRing k W) (orderedSecond k W)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := commonChartRing k W) (commonDenominator k W)
  change IsUnit (algebraMap (branchRing k) (commonChartRing k W) (orderedFirst k W * orderedSecond k W)) at h
  rw [map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩

def commonChartCoord (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (j : Bool) : Localization.Away W →+* commonChartRing k W :=
  IsLocalization.Away.lift W (g := (algebraMap (branchRing k) (commonChartRing k W)).comp
    (if j then orderedFirst k else orderedSecond k))
    (by cases j
        · exact (commonChart_coord_unit k W).2
        · exact (commonChart_coord_unit k W).1)
set_option maxHeartbeats 1000000 in
theorem commonChartStage (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (hW : closedEvaluation k 0 W ≠ 0)
    (s : Cocone (directionalDiagram k)) (q : Spec (.of (Localization.Away W)) ⟶ s.pt)
    (hq : ∀ n, Spec.map (CommRingCat.ofHom (chartReduction k W n)) ≫ q =
      chartStageMap k W n ≫ s.ι.app n)
    (e : (PowerSeries k)[X] →ₐ[k] branchRing k)
    (b : ∀ n, (seriesQuotient k n)[X] →+* bivariateStage k n)
    (hb : ∀ n, (b n).comp (directionalReduce k n) =
      (bivariateTruncation k n).comp ((powerSeriesTensor k).toRingHom.comp e.toRingHom))
    (j : Bool) (he : (if j then orderedFirst k else orderedSecond k) = e.toRingHom) (n : ℕ) :
    (iteratedSeriesCocone k).ι.app n ≫ Spec.map (CommRingCat.ofHom (commonChartDominant k W hW)) ≫
      Spec.map (CommRingCat.ofHom (commonChartCoord k W j)) ≫ q =
      (comparisonNat k e b hb).app n ≫ s.ι.app n := by
  have heval (x : (PowerSeries k)[X]) :
      commonChartDominant k W hW (commonChartCoord k W j (algebraMap _ _ x)) =
        powerSeriesTensor k (e x) := by
    rw [commonChartCoord, IsLocalization.Away.lift_eq, RingHom.comp_apply, he,
      commonChartDominant, IsLocalization.Away.lift_eq]
    rfl
  have hu : IsUnit (b n (seriesPolyReduce k n W)) := by
    have h := DFunLike.congr_fun (hb n) W
    change b n (seriesPolyReduce k n W) = bivariateTruncation k n (powerSeriesTensor k (e W)) at h
    rw [h, ← heval]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away W) W).map
      ((commonChartDominant k W hW).comp (commonChartCoord k W j))).map (bivariateTruncation k n)
  let E := IsLocalization.Away.lift (S := Localization.Away (seriesPolyReduce k n W))
    (g := b n) (seriesPolyReduce k n W) hu
  have hring : ((bivariateTruncation k n).comp (commonChartDominant k W hW)).comp
      (commonChartCoord k W j) = E.comp (chartReduction k W n) := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers W)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, heval]
    rw [chartReduction_eval, chartStageInclusion, CommRingCat.ofHom_apply]
    unfold E
    rw [IsLocalization.Away.lift_eq]
    exact (DFunLike.congr_fun (hb n) x).symm
  erw [iteratedSeriesCocone_leg, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    show CommRingCat.ofHom (commonChartCoord k W j) ≫
        (CommRingCat.ofHom (commonChartDominant k W hW) ≫ CommRingCat.ofHom (bivariateTruncation k n)) =
        CommRingCat.ofHom (chartReduction k W n) ≫ CommRingCat.ofHom E from CommRingCat.hom_ext hring,
    Spec.map_comp, Category.assoc, hq n]
  erw [← Category.assoc]
  exact congrArg (· ≫ s.ι.app n) (affineChart_commutes k (directionalComparison k e b hb n) (seriesPolyReduce k n W) hu)

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial TensorProduct Classical

theorem branchChart_classes (k : Type u) [Field k] [Infinite k]
    (W : (PowerSeries k)[X]) (hW : closedEvaluation k 0 W ≠ 0) :
    ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ closedEvaluation k a W ≠ 0 ∧ closedEvaluation k b W ≠ 0 := by
  let P := W.map PowerSeries.constantCoeff
  have hP : P ≠ 0 := by
    intro he
    apply hW
    change Polynomial.eval₂ PowerSeries.constantCoeff 0 W = 0
    rw [← Polynomial.eval_map, show W.map PowerSeries.constantCoeff = 0 from he, Polynomial.eval_zero]
  obtain ⟨a,ha⟩ : ∃ a : k, (P * Polynomial.X).eval a ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hP Polynomial.X_ne_zero) (Polynomial.zero_of_eval_zero _ h)
  obtain ⟨b,hb⟩ : ∃ b : k, (P * Polynomial.X * (Polynomial.X - Polynomial.C a)).eval b ≠ 0 := by
    by_contra! h
    have hX : (Polynomial.X - Polynomial.C a : k[X]) ≠ 0 := by
      intro hx
      have hx' := congrArg (fun f : k[X] => f.coeff 1) hx
      simp at hx'
    exact (mul_ne_zero (mul_ne_zero hP Polynomial.X_ne_zero) hX) (Polynomial.zero_of_eval_zero _ h)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
    mul_ne_zero_iff, sub_ne_zero] at ha hb
  refine ⟨a,b,ha.2,hb.1.2,hb.2.symm,?_,?_⟩
  · simpa [P, closedEvaluation, Polynomial.eval_map] using ha.1
  · simpa [P, closedEvaluation, Polynomial.eval_map] using hb.1.1

theorem branchChart_member (k : Type u) [Field k]
    (W : (PowerSeries k)[X]) (z : PrimeSpectrum (branchRing k))
    (a b : k) (ha : closedEvaluation k a W ≠ 0) (hb : closedEvaluation k b W ≠ 0)
    (hz₁ : PrimeSpectrum.comap (orderedFirst k) z ⤳ PrimeSpectrum.comap (closedEvaluation k a) (⊥ : PrimeSpectrum k))
    (hz₂ : PrimeSpectrum.comap (orderedSecond k) z ⤳ PrimeSpectrum.comap (closedEvaluation k b) (⊥ : PrimeSpectrum k)) :
    ∃ z' : PrimeSpectrum (commonChartRing k W),
      PrimeSpectrum.comap (algebraMap (branchRing k) (commonChartRing k W)) z' = z := by
  have h₁ : orderedFirst k W ∉ z.asIdeal := by
    intro h
    apply ha
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hz₁ h
  have h₂ : orderedSecond k W ∉ z.asIdeal := by
    intro h
    apply hb
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hz₂ h
  change z ∈ Set.range _
  rw [PrimeSpectrum.localization_away_comap_range _ (commonDenominator k W)]
  exact (PrimeSpectrum.mem_basicOpen _ _).mpr (fun h => (z.isPrime.mem_or_mem h).elim h₁ h₂)

theorem localizedBranch_specializes (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (z : PrimeSpectrum (Localization.Away W)) (a : k)
    (ha : closedEvaluation k a W ≠ 0)
    (hz : PrimeSpectrum.comap (algebraMap (PowerSeries k)[X] (Localization.Away W)) z ⤳
      PrimeSpectrum.comap (closedEvaluation k a) (⊥ : PrimeSpectrum k)) :
    ∃ x : PrimeSpectrum (Localization.Away (seriesPolyReduce k 0 W)),
      z ⤳ (Spec.map (CommRingCat.ofHom (chartReduction k W 0))) x ∧
      chartStageMap k W 0 x = (directionalZeroIso k).inv (projectiveLinePoint k a) := by
  let F := stageZeroEval k a
  have hF := stageZeroEval_comp k a
  have hU : IsUnit (F (seriesPolyReduce k 0 W)) :=
    isUnit_iff_ne_zero.mpr (show (F.toRingHom.comp (seriesPolyReduce k 0)) W ≠ 0 by rw [hF]; exact ha)
  let G := IsLocalization.Away.lift (S := Localization.Away (seriesPolyReduce k 0 W))
    (g := F.toRingHom) (seriesPolyReduce k 0 W) hU
  let p := (⊥ : PrimeSpectrum k)
  let x := PrimeSpectrum.comap G p
  refine ⟨x,?_,?_⟩
  · let E := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k)[X] (Localization.Away W)))
    apply E.isOpenEmbedding.isEmbedding.specializes_iff.mp
    have he : E ((Spec.map (CommRingCat.ofHom (chartReduction k W 0))) x) =
        PrimeSpectrum.comap (closedEvaluation k a) p := by
      apply PrimeSpectrum.ext
      ext y
      change (G (chartReduction k W 0 (algebraMap _ _ y)) = 0) ↔ closedEvaluation k a y = 0
      unfold G
      rw [chartReduction_eval, chartStageInclusion, CommRingCat.ofHom_apply, IsLocalization.Away.lift_eq,
        ← RingHom.comp_apply, hF]
    rw [he]
    exact hz
  · have hX : chartStageMap k W 0 x = relativeLinePolynomialPoint k F p :=
      congrArg (fun g : Spec (.of k) ⟶ _ => g p) (affineChart_commutes k F _ hU)
    rw [hX]
    exact stageZeroEval_point k a

theorem commonChart_coord_at (k : Type u) [Field k] (W : (PowerSeries k)[X])
    (x : PrimeSpectrum (commonChartRing k W)) (j : Bool) :
    PrimeSpectrum.comap (algebraMap (PowerSeries k)[X] (Localization.Away W))
      (PrimeSpectrum.comap (commonChartCoord k W j) x) =
    PrimeSpectrum.comap (if j then orderedFirst k else orderedSecond k)
      (PrimeSpectrum.comap (algebraMap (branchRing k) (commonChartRing k W)) x) := by
  ext r
  change commonChartCoord k W j (algebraMap _ _ r) ∈ x.asIdeal ↔
    algebraMap _ _ ((if j then orderedFirst k else orderedSecond k) r) ∈ x.asIdeal
  rw [commonChartCoord, IsLocalization.Away.lift_eq]
  rfl

/- A single point in the common chart gives two specializations, one in
each open copy of the double. Agreement of the ordered maps would put
its image in the intersection, although its projection lies on the conic. -/
theorem branchChart_contradiction (k : Type u) [Field k] [Infinite k]
    (α : directionalDiagram k ⟶ thickenings (projectiveLineInPlane k))
    (hα : ∀ n, (directionalCocone k).ι.app n ≫ directionalQuotient k =
      α.app n ≫ (thickeningLegs (projectiveLineInPlane k)).app n)
    (x : Cocone (thickenings (projectiveLineInPlane k))) (hx : IsColimit x)
    (W : (PowerSeries k)[X]) (hW : closedEvaluation k 0 W ≠ 0)
    (q : Spec (.of (Localization.Away W)) ⟶ x.pt)
    (hq : ∀ n, Spec.map (CommRingCat.ofHom (chartReduction k W n)) ≫ q =
      chartStageMap k W n ≫ α.app n ≫ x.ι.app n)
    (hqY : q ≫ hx.desc (Cocone.mk _ (thickeningLegs (projectiveLineInPlane k))) =
      chartMap k W ≫ directionalQuotient k)
    (hcoincide : Spec.map (CommRingCat.ofHom (commonChartCoord k W true)) ≫ q =
      Spec.map (CommRingCat.ofHom (commonChartCoord k W false)) ≫ q) : False := by
  let j := projectiveLineInPlane k
  letI : IsClosedImmersion j := projectiveLineInPlane_closed k
  obtain ⟨a,b,ha,hb,hab,haW,hbW⟩ := branchChart_classes k W hW
  let c := -a / b
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  have hEq : a + c * b = 0 := by
    dsimp [c]
    rw [div_mul_cancel₀ _ hb, add_neg_cancel]
  obtain ⟨z,hzl,hzr,hD⟩ := finite_branch_prime k a b c hc hEq
  obtain ⟨z',hz'⟩ := branchChart_member k W z a b haW hbW hzl hzr
  let l := PrimeSpectrum.comap (commonChartCoord k W true) z'
  let r := PrimeSpectrum.comap (commonChartCoord k W false) z'
  have hl := commonChart_coord_at k W z' true
  have hr := commonChart_coord_at k W z' false
  rw [hz'] at hl hr
  obtain ⟨u,hu,hu0⟩ := localizedBranch_specializes k W l a haW (hl.symm ▸ hzl)
  obtain ⟨v,hv,hv0⟩ := localizedBranch_specializes k W r b hbW (hr.symm ▸ hzr)
  let Y := (projectiveSpace k 2).left
  let D : Y.Opens := Proj.basicOpen (polyGrading k (Fin 3)) (branchConic k a b c)
  let A := j (projectiveLinePoint k a)
  let B := j (projectiveLinePoint k b)
  have hne : A ≠ B := fun h =>
    hab (projectiveLinePoint_injective k (j.isClosedEmbedding.injective h))
  obtain ⟨s,e,hfold,hs⟩ := doubleThickenings j D A B
    (projectiveLinePoint_image_closed k a) (projectiveLinePoint_image_closed k b)
    hne (conic_meets_line k a b c hc)
  let g := hx.desc s ≫ e.hom
  let fold : pushout D.ι D.ι ⟶ Y := pushout.desc (𝟙 Y) (𝟙 Y) rfl
  have hg : g ≫ fold = hx.desc (Cocone.mk _ (thickeningLegs j)) := by
    apply hx.hom_ext
    intro n
    unfold g
    rw [← Category.assoc, ← Category.assoc, hx.fac, Category.assoc, hfold, hx.fac]
  have hZ (t : k) : (thickeningLegs j).app 0
      (α.app 0 ((directionalZeroIso k).inv (projectiveLinePoint k t))) =
      j (projectiveLinePoint k t) := by
    change (α.app 0 ≫ (thickeningLegs j).app 0) _ = _
    rw [← hα, directionalQuotientLegs_fac, directionalQuotient_zero]
    exact congrArg j (congrArg (fun f : (projectiveSpace k 1).left ⟶ _ => f (projectiveLinePoint k t))
      (directionalZeroIso k).inv_hom_id)
  have hQ (p : PrimeSpectrum (Localization.Away (seriesPolyReduce k 0 W))) :
      g (q ((Spec.map (CommRingCat.ofHom (chartReduction k W 0))) p)) =
      e.hom (s.ι.app 0 (α.app 0 (chartStageMap k W 0 p))) := by
    change (Spec.map (CommRingCat.ofHom (chartReduction k W 0)) ≫ q ≫ g) p = _
    unfold g
    rw [← Category.assoc, hq, Category.assoc, Category.assoc, ← Category.assoc (x.ι.app 0), hx.fac]
    rfl
  let L : Y ⟶ pushout D.ι D.ι := pushout.inl D.ι D.ι
  let R : Y ⟶ pushout D.ι D.ι := pushout.inr D.ι D.ι
  letI : IsOpenImmersion L :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span D.ι D.ι) WalkingSpan.left))
  letI : IsOpenImmersion R :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span D.ι D.ι) WalkingSpan.right))
  have hL : g (q l) ∈ L.opensRange := by
    apply (hu.map (q ≫ g).continuous).mem_open L.opensRange.isOpen
    change g (q ((Spec.map (CommRingCat.ofHom (chartReduction k W 0))) u)) ∈ _
    rw [hQ, hu0, (hs 0 _).1 (hZ a ▸ hne)]
    exact ⟨_,rfl⟩
  have hR : g (q r) ∈ R.opensRange := by
    apply (hv.map (q ≫ g).continuous).mem_open R.opensRange.isOpen
    change g (q ((Spec.map (CommRingCat.ofHom (chartReduction k W 0))) v)) ∈ _
    rw [hQ, hv0, (hs 0 _).2 (hZ b ▸ hne.symm)]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := hL
  obtain ⟨p',hp'⟩ := hR
  have hEqu : q l = q r :=
    congrArg (fun m : Spec (.of (commonChartRing k W)) ⟶ x.pt => m z') hcoincide
  have hpD : p ∉ D := by
    have hf : p = (chartMap k W ≫ directionalQuotient k) l := by
      calc
        p = fold (L p) := by
          change p = (L ≫ fold) p
          rw [show L ≫ fold = 𝟙 Y from pushout.inl_desc _ _ _]
          rfl
        _ = (chartMap k W ≫ directionalQuotient k) l := by
          rw [hp]
          change (q ≫ g ≫ fold) l = _
          rw [hg,hqY]
    have he : chartMap k W l = leftBranch k z := by
      have h := congrArg (fun y : PrimeSpectrum ((PowerSeries k)[X]) => finiteLineChart k _ y) hl
      change chartMap k W l = _
      rw [show leftBranch k = Spec.map (CommRingCat.ofHom (orderedFirstAlg k).toRingHom) ≫
          finiteLineChart k (PowerSeries k) from by
        rw [finiteLineChart, relativeLinePolynomialPoint_comp, AlgHom.comp_id]
        rfl]
      exact h
    rw [hf]
    change directionalQuotient k (chartMap k W l) ∉ D
    rw [he]
    exact (congrArg (fun f : Spec (.of (branchRing k)) ⟶ _ => f z) (branchQuotient_left k)).symm ▸ hD
  exact double_inl_ne_inr D p p' hpD (hp.trans ((congrArg g hEqu).trans hp'.symm))

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_385291
open scoped Polynomial Classical

/- Local extension at the special origin. The last clause records uniqueness
after composition with any compatible map to a separated scheme. -/
private theorem localDirectionalExtension (k : Type u) [Field k] [Infinite k]
    (s : Cocone (directionalDiagram k)) (V : s.pt.Opens) (hV : IsAffine V.toScheme)
    (h₀ : s.ι.app 0 ((directionalZeroIso k).inv (projectiveLinePoint k 0)) ∈ V) :
    ∃ W : (PowerSeries k)[X], closedEvaluation k 0 W ≠ 0 ∧
      ∃ q : Spec (.of (Localization.Away W)) ⟶ V.toScheme,
        (∀ n, Spec.map (CommRingCat.ofHom (chartReduction k W n)) ≫ (q ≫ V.ι) =
          chartStageMap k W n ≫ s.ι.app n) ∧
        ∀ (Y : Scheme.{u}) [Y.IsSeparated] (g : s.pt ⟶ Y) (p : (directionalCocone k).pt ⟶ Y),
          (∀ n, s.ι.app n ≫ g = (directionalCocone k).ι.app n ≫ p) →
          q ≫ V.ι ≫ g = chartMap k W ≫ p := by
  letI : IsAffine V.toScheme := hV
  have h := generic_stage_mem k s V ⟨_,h₀⟩
  obtain ⟨W,hu,F,hW,hF,hland⟩ := refineAffineSections k s V h₀ h
  refine ⟨W,hW,affineFromRing F,?_,?_⟩
  · exact fun n => affineCoconeStage k s V hV h W hu F hF n (hland n)
  · intro Y _ g p hg
    exact affineExtension_to_plane k s V hV h W hu F hF Y g p hg
set_option maxHeartbeats 1000000 in
theorem directional_local_obstruction (k : Type u) [Field k] [Infinite k]
    (hc : HasColimit (thickenings (projectiveLineInPlane k))) : False := by
  with_unfolding_all
    let j := projectiveLineInPlane k
    let D := directionalDiagram k
    let c := directionalCocone k
    let d := powerSeriesDominant k
    let w := iteratedSeriesCocone k
    let e := directionalZeroIso k
    let f := directionalQuotient k
    let l := leftBranch k
    let r := rightBranch k
    let β₁ := leftComparison k
    let β₂ := rightComparison k
    let fs := directionalQuotientLegs k
    have hqe (n : ℕ) : QuasiCompact (D.map (homOfLE (Nat.zero_le n))) := by
      letI := directionalStage_closed k n
      infer_instance
    have hqf (n : ℕ) : QuasiCompact (fs.app n) := directionalQuotientLegs_quasiCompact k n
    have he (n : ℕ) : (D.map (homOfLE (Nat.zero_le n))).ker ^ (n + 1) = ⊥ := directionalStage_kernel k n
    let α := thickeningFactorDiagram j fs e.hom (directionalQuotient_zero k).symm hqe hqf he
    have hfac (n : ℕ) : c.ι.app n ≫ f = α.app n ≫ (thickeningLegs j).app n := by
      have ha := NatTrans.congr_app
        (thickeningFactorDiagram_fac j fs e.hom (directionalQuotient_zero k).symm hqe hqf he) n
      exact (directionalQuotientLegs_fac k n).trans ha.symm
    have h₁ (n : ℕ) : w.ι.app n ≫ d ≫ l = β₁.app n ≫ c.ι.app n :=
      (directionalComparison_fac k (orderedFirstAlg k) (bivariateFirstStage k) (bivariateFirstStage_factor k) n).symm
    have h₂ (n : ℕ) : w.ι.app n ≫ d ≫ r = β₂.app n ≫ c.ι.app n :=
      (directionalComparison_fac k (orderedSecondAlg k) (bivariateSecondStage k) (bivariateSecondStage_factor k) n).symm
    have hcomp : β₁ ≫ α = β₂ ≫ α := by
      apply NatTrans.ext
      funext n
      let i := (thickeningLegs j).app n
      haveI : Mono i := by
        change Mono ((j.ker ^ (n + 1)).subschemeι)
        infer_instance
      apply (cancel_mono i).mp
      change (β₁.app n ≫ α.app n) ≫ i = (β₂.app n ≫ α.app n) ≫ i
      rw [Category.assoc, Category.assoc, ← hfac n,
        ← Category.assoc, ← Category.assoc, ← h₁ n, ← h₂ n]
      change (w.ι.app n ≫ d ≫ l) ≫ f = (w.ι.app n ≫ d ≫ r) ≫ f
      calc
        _ = (w.ι.app n ≫ d) ≫ (l ≫ f) :=
          (congrArg (· ≫ f) (Category.assoc (w.ι.app n) d l).symm).trans
            (Category.assoc (w.ι.app n ≫ d) l f)
        _ = (w.ι.app n ≫ d) ≫ (r ≫ f) :=
          congrArg ((w.ι.app n ≫ d) ≫ ·)
            ((branchQuotient_left k).trans (branchQuotient_right k).symm)
        _ = _ := ((congrArg (· ≫ f) (Category.assoc (w.ι.app n) d r).symm).trans
            (Category.assoc (w.ι.app n ≫ d) r f)).symm
    let x := colimit.cocone (thickenings j)
    let hx := colimit.isColimit (thickenings j)
    let s := pullCocone α x
    let o := e.inv (projectiveLinePoint k 0)
    obtain ⟨V,hV,ho,_⟩ := exists_isAffineOpen_mem_and_subset
      (X := s.pt) (U := ⊤) (x := s.ι.app 0 o) (by trivial)
    obtain ⟨W,hW,q₀,hq,hsep⟩ := localDirectionalExtension k s V hV ho
    letI : IsAffine V.toScheme := hV
    let q := q₀ ≫ V.ι
    let Y := (projectiveSpace k 2).left
    letI : IsProper (projectiveSpace k 2).hom := projectiveSpace_proper k 2
    letI : Y.IsSeparated := by
      constructor
      rw [← terminal.comp_from (projectiveSpace k 2).hom]
      infer_instance
    let g := hx.desc (Cocone.mk _ (thickeningLegs j))
    have hg' (n : ℕ) : s.ι.app n ≫ g = c.ι.app n ≫ f := by
      change (α.app n ≫ x.ι.app n) ≫ g = _
      rw [Category.assoc, hx.fac]
      exact (hfac n).symm
    have hqY : q ≫ g = chartMap k W ≫ f := by
      erw [Category.assoc]
      exact hsep Y g f hg'
    apply branchChart_contradiction k α hfac x hx W hW q hq hqY
    let M := commonChartDominant k W hW
    erw [← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ V.ι)
    apply spec_map_cancel_affine M (commonChartDominant_injective k W hW)
    apply (cancel_mono V.ι).mp
    apply (iteratedSeriesIsColimit k).hom_ext
    intro n
    simp only [Category.assoc]
    erw [commonChartStage k W hW s q hq (orderedFirstAlg k)
      (bivariateFirstStage k) (bivariateFirstStage_factor k) true rfl n,
      commonChartStage k W hW s q hq (orderedSecondAlg k)
      (bivariateSecondStage k) (bivariateSecondStage_factor k) false rfl n]
    change β₁.app n ≫ α.app n ≫ x.ι.app n = β₂.app n ≫ α.app n ≫ x.ι.app n
    simp only [← Category.assoc]
    exact congrArg (· ≫ x.ι.app n) (NatTrans.congr_app hcomp n)

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385291.main) := by
  intro h
  let k := ULift ℚ
  let C := projectiveSpace k 1
  have hC := h k C
  have huniv := projectiveLineSquare_descend k (linePairQuotient_universal k)
  let B : SymmetricPower C 2 := ⟨projectiveSpace k 2, projectiveLineSquare k,
    projectiveLineSquare_invariant k, huniv⟩
  have heq := projectiveLineSquare_append k
  let j : C ⟶ B.scheme := projectiveLineInPlaneOver k
  have hj : IsClosedImmersion j.left := projectiveLineInPlane_closed k
  have hi := projectiveSpace_integral k 1
  have hs := projectiveLine_smooth k
  have hp : IsProjective C := ⟨1, 𝟙 C, by
    change IsClosedImmersion (𝟙 C.left)
    infer_instance⟩
  exact directional_local_obstruction k (hC hi hs hp (projectiveLine_zero k) 1 (symmetricPowerOne C) B j hj heq)
