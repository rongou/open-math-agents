import OMAStatements.S_mo_326963

/-
Crux. For every commutative ring R, maximal ideal I of R, and R-modules
U, V, W with V and W projective, let f : U →ₗ[R] V and g : V →ₗ[R] W
be any linear maps with g ∘ f = 0. Suppose base change of f and g to
the field R/I is exact at (R/I) ⊗[R] V. Then for every x : V with
g x = 0 and every r : ℕ, there exists y : U with x − f y ∈ I^r V.
A split contraction over the field lifts to R. The resulting homotopy
operator sends a cycle in I^r V into I^(r+1) V and preserves its class.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_326963
open scoped TensorProduct

section

variable {R U V W : Type} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private theorem approximate_boundary (I : Ideal R)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (hgf : g.comp f = 0)
    (s : V →ₗ[R] U) (t : W →ₗ[R] V)
    (h : ∀ v, v - f (s v) - t (g v) ∈ I • (⊤ : Submodule R V))
    (x : V) (hx : g x = 0) (r : ℕ) :
    ∃ y : U, x - f y ∈ I ^ r • (⊤ : Submodule R V) := by
  let u : V →ₗ[R] V := LinearMap.id - f.comp s - t.comp g
  have hu : Submodule.map u ⊤ ≤ I • (⊤ : Submodule R V) := by
    rintro _ ⟨v, -, rfl⟩
    exact h v
  have hstep (k : ℕ) :
      Submodule.map u (I ^ k • (⊤ : Submodule R V)) ≤ I ^ (k+1) • ⊤ := by
    rw [Submodule.map_smul'', pow_succ, Submodule.mul_smul]
    exact Submodule.smul_mono le_rfl hu
  have hzero (v : U) : g (f v) = 0 := DFunLike.congr_fun hgf v
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨y, hy⟩ := ih
    have hcycle : g (x - f y) = 0 := by rw [map_sub, hx, hzero, sub_zero]
    have hunfold : u (x - f y) = x - f (y + s (x - f y)) := by
      simp [u, hcycle, sub_sub]
    exact ⟨y + s (x - f y), hunfold ▸ hstep r ⟨_, hy, rfl⟩⟩

end

section

variable {k U V W : Type} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

private theorem exact_has_contraction
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (h : Function.Exact f g) :
    ∃ (s : V →ₗ[k] U) (t : W →ₗ[k] V), ∀ v, f (s v) + t (g v) = v := by
  obtain ⟨a, ha⟩ := g.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr g.surjective_rangeRestrict)
  obtain ⟨b, hb⟩ := g.range.subtype.exists_leftInverse_of_injective g.range.ker_subtype
  let t := a.comp b
  have ht (v : V) : g (t (g v)) = g v := by
    have hbv : b (g v) = g.rangeRestrict v := DFunLike.congr_fun hb (g.rangeRestrict v)
    exact congrArg Subtype.val (show g.rangeRestrict (a (b (g v))) = g.rangeRestrict v by
      rw [hbv]
      exact DFunLike.congr_fun ha (g.rangeRestrict v))
  let d : V →ₗ[k] V := LinearMap.id - t.comp g
  have hd (v : V) : d v ∈ f.range := by
    have hgv : g (d v) = 0 := by simp [d, ht]
    exact (h (d v)).mp hgv
  let d' : V →ₗ[k] f.range := d.codRestrict _ hd
  obtain ⟨c, hc⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  refine ⟨c.comp d', t, ?_⟩
  intro v
  have hfv : f ((c.comp d') v) = d v := congrArg Subtype.val (DFunLike.congr_fun hc (d' v))
  rw [hfv]
  exact sub_add_cancel _ _

end

section

variable {R U V W : Type} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private theorem approximate_boundary_of_exact_reduction
    (I : Ideal R) [I.IsMaximal] [Module.Projective R V] [Module.Projective R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (hgf : g.comp f = 0)
    (hex : Function.Exact (LinearMap.baseChange (R ⧸ I) f)
      (LinearMap.baseChange (R ⧸ I) g))
    (x : V) (hx : g x = 0) (r : ℕ) :
    ∃ y : U, x - f y ∈ I ^ r • (⊤ : Submodule R V) := by
  let K := R ⧸ I
  letI : Field K := Ideal.Quotient.field I
  let π (T : Type) [AddCommGroup T] [Module R T] : T →ₗ[R] K ⊗[R] T :=
    TensorProduct.mk R K T 1
  have π_eq (T : Type) [AddCommGroup T] [Module R T] (z : T) :
      TensorProduct.quotTensorEquivQuotSMul T I (π T z) =
        Submodule.Quotient.mk z :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I z
  have π_surj (T : Type) [AddCommGroup T] [Module R T] : Function.Surjective (π T) := by
    intro z
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R T))
      (TensorProduct.quotTensorEquivQuotSMul T I z)
    refine ⟨v, (TensorProduct.quotTensorEquivQuotSMul T I).injective ?_⟩
    exact (π_eq T v).trans hv
  obtain ⟨s', t', hst⟩ := exact_has_contraction
    (LinearMap.baseChange K f) (LinearMap.baseChange K g) hex
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (π U) ((s'.restrictScalars R).comp (π V)) (π_surj U)
  obtain ⟨t, ht⟩ := Module.projective_lifting_property
    (π V) ((t'.restrictScalars R).comp (π W)) (π_surj V)
  refine approximate_boundary I f g hgf s t (fun v => ?_) x hx r
  have hf (u : U) : π V (f u) = LinearMap.baseChange K f (π U u) :=
    (LinearMap.baseChange_tmul (A := K) f 1 u).symm
  have hg (z : V) : π W (g z) = LinearMap.baseChange K g (π V z) :=
    (LinearMap.baseChange_tmul (A := K) g 1 z).symm
  have hs' : π U (s v) = s' (π V v) := DFunLike.congr_fun hs v
  have ht' : π V (t (g v)) = t' (π W (g v)) := DFunLike.congr_fun ht (g v)
  have hz : π V (v - f (s v) - t (g v)) = 0 := by
    rw [map_sub, map_sub, hf, hs', ht', hg, sub_sub, hst, sub_self]
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← π_eq, hz, map_zero]

end

private theorem eq_zero_of_mem_powers_of_maximal {A : Type} {V : Type*}
    [CommRing A] [IsNoetherianRing A] [AddCommGroup V] [Module A V]
    [Module.Finite A V] {v : V} {M I : Ideal A} [M.IsMaximal]
    (hI : I ≤ M) (hv : ∀ r : ℕ, v ∈ I ^ r • (⊤ : Submodule A V))
    (hvM : (Submodule.span A {v}).annihilator ≤ M) : v = 0 := by
  exfalso
  obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff v).mp
    ((Submodule.mem_iInf _).mpr hv)
  have hs : (1 : A) - (r : A) ∈ (Submodule.span A {v}).annihilator := by
    rw [Submodule.mem_annihilator_span_singleton, sub_smul, one_smul, hr, sub_self]
  have h1 : (1 : A) ∈ M := by
    simpa using M.add_mem (hvM hs) (hI r.property)
  exact (Ideal.IsMaximal.ne_top inferInstance) (M.eq_top_iff_one.mpr h1)

section

variable {A : Type} [CommRing A]

private theorem lift_cycle_of_quasiIso {S T : ShortComplex (ModuleCat A)}
    (q : S ⟶ T) [ShortComplex.QuasiIso q] (z : T.X₂) (hz : T.g z = 0) :
    ∃ x : S.X₂, S.g x = 0 ∧ ∃ y : T.X₁, T.f y = z - q.τ₂ x := by
  let a : T.cycles := T.moduleCatCyclesIso.inv ⟨z, hz⟩
  have ha : T.iCycles a = z := by
    change (T.moduleCatCyclesIso.inv ≫ T.iCycles) ⟨z, hz⟩ = z
    rw [T.moduleCatCyclesIso_inv_iCycles]
    rfl
  have hsurj : Function.Surjective (S.homologyπ ≫ ShortComplex.homologyMap q) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨b, hb⟩ := hsurj (T.homologyπ a)
  have hbi : S.g (S.iCycles b) = 0 := by
    change (S.iCycles ≫ S.g) b = 0
    rw [S.iCycles_g]
    rfl
  refine ⟨S.iCycles b, hbi, ?_⟩
  apply (T.moduleCat_pOpcycles_eq_iff z (q.τ₂ (S.iCycles b))).mp
  have hhom := congrArg T.homologyι hb
  change (S.homologyπ ≫ ShortComplex.homologyMap q ≫ T.homologyι) b =
    (T.homologyπ ≫ T.homologyι) a at hhom
  rw [ShortComplex.π_homologyMap_ι, ShortComplex.homology_π_ι] at hhom
  simpa only [ModuleCat.comp_apply, ha] using hhom.symm


private theorem exact_of_local_approximation [IsNoetherianRing A]
    (T : ShortComplex (ModuleCat A)) [Module.Finite A T.X₂]
    (h : ∀ (M : Ideal A), M.IsMaximal →
      ∃ (I : Ideal A), I ≤ M ∧
      ∃ (S : ShortComplex (ModuleCat A)) (q : S ⟶ T), ShortComplex.QuasiIso q ∧
        ∀ (x : S.X₂), S.g x = 0 → ∀ r : ℕ,
          ∃ y : S.X₁, x - S.f y ∈ I ^ r • (⊤ : Submodule A S.X₂)) :
    T.Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro z hz
  let V := T.X₂ ⧸ T.f.hom.range
  let π : T.X₂ →ₗ[A] V := T.f.hom.range.mkQ
  letI : Module.Finite A V := Module.Finite.of_surjective π (Submodule.mkQ_surjective _)
  let v : V := π z
  suffices hv : v = 0 by
    exact (Submodule.Quotient.mk_eq_zero _).mp hv
  by_contra hv
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Submodule.span A {v}).annihilator (by
    intro ht
    apply hv
    have h1 : (1 : A) ∈ (Submodule.span A {v}).annihilator := by rw [ht]; trivial
    simpa [Submodule.mem_annihilator_span_singleton] using h1)
  letI := hM
  obtain ⟨I, hI, S, q, hq, happrox⟩ := h M hM
  letI := hq
  obtain ⟨x, hx, y, hy⟩ := lift_cycle_of_quasiIso q z hz
  have hπ (u : T.X₁) : π (T.f u) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩
  have hcomm (u : S.X₁) : q.τ₂ (S.f u) = T.f (q.τ₁ u) := by
    change (S.f ≫ q.τ₂) u = (q.τ₁ ≫ T.f) u
    rw [q.comm₁₂]
  apply hv
  refine eq_zero_of_mem_powers_of_maximal hI (fun r => ?_) hle
  obtain ⟨w, hw⟩ := happrox x hx r
  let l := π.comp q.τ₂.hom
  have hl : l (x - S.f w) = v := by
    have hz' : π z = π (q.τ₂ x) := by
      have hz'' : π (z - q.τ₂ x) = 0 := hy ▸ hπ y
      exact sub_eq_zero.mp (by simpa only [map_sub] using hz'')
    change π (q.τ₂ (x - S.f w)) = π z
    rw [map_sub, map_sub, hcomm, hπ, sub_zero, hz']
  have hm : Submodule.map l (I ^ r • ⊤) ≤ I ^ r • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hl ▸ hm ⟨_, hw, rfl⟩

end

section

open HomologicalComplex

variable {A : Type} [CommRing A]

private theorem diskRel (j : ℤ) : (ComplexShape.up ℤ).Rel (j - 1) j := by
  change j - 1 + 1 = j
  omega

private theorem diskNe (j : ℤ) : j - 1 ≠ j := by omega

private noncomputable abbrev disk (B : ModuleCat A) (j : ℤ) :=
  double (𝟙 B) (diskRel j)

private noncomputable abbrev diskIso₀ (B : ModuleCat A) (j : ℤ) :=
  doubleXIso₀ (𝟙 B) (diskRel j)

private noncomputable abbrev diskIso₁ (B : ModuleCat A) (j : ℤ) :=
  doubleXIso₁ (𝟙 B) (diskRel j) (diskNe j)

private noncomputable def diskComponent {P : CochainComplex (ModuleCat A) ℤ}
    {B : ModuleCat A} (j : ℤ) (u : P.X j ⟶ B) (k : ℤ) : P.X k ⟶ (disk B j).X k :=
  if hk : k = j then
    eqToHom (congrArg P.X hk) ≫ u ≫ (diskIso₁ B j).inv ≫
      eqToHom (congrArg (disk B j).X hk.symm)
  else if hk : k = j - 1 then
    P.d k j ≫ u ≫ (diskIso₀ B j).inv ≫ eqToHom (congrArg (disk B j).X hk.symm)
  else 0

private noncomputable def toDisk {P : CochainComplex (ModuleCat A) ℤ} {B : ModuleCat A}
    (j : ℤ) (u : P.X j ⟶ B) : P ⟶ disk B j where
  f := diskComponent j u
  comm' i k hik := by
    change i + 1 = k at hik
    by_cases hk : k = j
    · rcases hk with rfl
      have hi : i = k - 1 := by omega
      rw [hi]
      simp [diskComponent, diskNe, double_d _ _ (diskNe k)]
    · by_cases hi : i = j - 1
      · exfalso
        apply hk
        omega
      · rw [double_d_eq_zero₁ _ _ _ _ hk, comp_zero]
        by_cases hk' : k = j - 1
        · simp [diskComponent, hk, hk', d_comp_d_assoc]
        · simp [diskComponent, hk, hk']

private theorem prev_eq (j : ℤ) : (ComplexShape.up ℤ).prev j = j - 1 := by
  exact (ComplexShape.up ℤ).prev_eq' (diskRel j)

private theorem next_eq (j : ℤ) : (ComplexShape.up ℤ).next j = j + 1 := by
  have h : (ComplexShape.up ℤ).Rel j (j+1) := rfl
  exact (ComplexShape.up ℤ).next_eq' h

private theorem disk_exact (B : ModuleCat A) (j k : ℤ) : (disk B j).ExactAt k := by
  apply ((disk B j).exactAt_iff' (k-1) k (k+1) (prev_eq k) (next_eq k)).2
  by_cases hk : k = j
  · subst k
    apply (ShortComplex.moduleCat_exact_iff _).2
    intro v hv
    haveI : Epi ((disk B j).d (j - 1) j) := by
      rw [double_d _ _ (diskNe j)]
      infer_instance
    exact (ModuleCat.epi_iff_surjective ((disk B j).d (j - 1) j)).mp inferInstance v
  · by_cases hk' : k = j - 1
    · have hk'' : k + 1 = j := by omega
      haveI : Mono ((disk B j).d k (k+1)) := by
        rw [hk'', hk', double_d _ _ (diskNe j)]
        infer_instance
      apply (ShortComplex.moduleCat_exact_iff _).2
      intro v hv
      have H : Function.Injective ((disk B j).d k (k+1)) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      change ((disk B j).d k (k+1)) v = 0 at hv
      have hv₀ : v = 0 := H (hv.trans ((disk B j).d k (k+1)).hom.map_zero.symm)
      exact ⟨0, hv₀.symm ▸ ((disk B j).d (k-1) k).hom.map_zero⟩
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_double_X (𝟙 B) (diskRel j) k hk' hk)

private theorem dgp_projective {P : CochainComplex (ModuleCat A) ℤ}
    (hP : DGProjective P) (j : ℤ) : Module.Projective A (P.X j) := by
  letI : Projective (P.X j) := ⟨by
    intro B C f e he
    let q : disk B j ⟶ disk C j := toDisk j ((diskIso₁ B j).hom ≫ e)
    have hq : QuasiIso q := by
      constructor
      intro k
      exact (quasiIsoAt_iff_exactAt q k (disk_exact B j k)).2 (disk_exact C j k)
    have hqe (k : ℤ) : Epi (q.f k) := by
      by_cases hk : k = j
      · subst k
        dsimp [q, toDisk]
        simpa [diskComponent] using (inferInstance : Epi ((diskIso₁ B j).hom ≫ e ≫ (diskIso₁ C j).inv))
      · by_cases hk' : k = j - 1
        · subst k
          dsimp [q, toDisk]
          simp [diskComponent, diskNe, double_d _ _ (diskNe j)]
          infer_instance
        · exact (isZero_double_X (𝟙 C) (diskRel j) k hk' hk).epi _
    letI := hP q hq hqe
    let sq : CommSq (0 : HomologicalComplex.zero ⟶ disk B j) (0 : HomologicalComplex.zero ⟶ P)
        q (toDisk j f) := ⟨by simp⟩
    refine ⟨sq.lift.f j ≫ (diskIso₁ B j).hom, ?_⟩
    have h := congrArg (fun v : P ⟶ disk C j => v.f j ≫ (diskIso₁ C j).hom) sq.fac_right
    change (sq.lift.f j ≫ q.f j) ≫ (diskIso₁ C j).hom =
      (toDisk j f).f j ≫ (diskIso₁ C j).hom at h
    simpa [q, toDisk, diskComponent, Category.assoc] using h⟩
  exact ModuleCat.projective_of_module_projective _

end

section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] (I : Ideal R) [Algebra R B] [Algebra A B] [Algebra (R ⧸ I) B]
  [IsScalarTower R A B] [IsScalarTower R (R ⧸ I) B]
  [Algebra.IsPushout R (R ⧸ I) A B]
  {U V W : Type} [AddCommGroup U] [Module R U] [Module A U] [IsScalarTower R A U]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
  [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

private theorem exact_quotient_of_pushout (f : U →ₗ[A] V) (g : V →ₗ[A] W)
    (h : Function.Exact (LinearMap.baseChange B f) (LinearMap.baseChange B g)) :
    Function.Exact (LinearMap.baseChange (R ⧸ I) (f.restrictScalars R))
      (LinearMap.baseChange (R ⧸ I) (g.restrictScalars R)) := by
  let e (T : Type) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T] :=
    (Algebra.IsPushout.cancelBaseChange R (R ⧸ I) A B T).symm
  have comm (L N : Type) [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
      [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
      (l : L →ₗ[A] N) (x : (R ⧸ I) ⊗[R] L) :
      e N (LinearMap.baseChange (R ⧸ I) (l.restrictScalars R) x) =
        LinearMap.baseChange B l (e L x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a u =>
      simp [e, LinearMap.baseChange_tmul, Algebra.IsPushout.cancelBaseChange_symm_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro v
  constructor
  · intro hv
    have he : LinearMap.baseChange B g (e V v) = 0 := by
      rw [← comm V W g, hv, map_zero]
    obtain ⟨u, hu⟩ := (h (e V v)).mp he
    refine ⟨(e U).symm u, (e V).injective ?_⟩
    rw [comm U V f, LinearEquiv.apply_symm_apply, hu]
  · rintro ⟨u, rfl⟩
    apply (e W).injective
    rw [comm V W g, comm U V f, map_zero]
    exact (h _).mpr ⟨e U u, rfl⟩

end

section

variable (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

private theorem projective_restrictScalars [Module.Free R A] [Module.Projective A M] :
    Module.Projective R M := by
  obtain ⟨N, _, _, _, s, t, hst⟩ := (Module.Projective.iff_split (R := A) (P := M)).mp inferInstance
  letI : Module R N := Module.compHom N (algebraMap R A)
  letI : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module.Free R N := Module.Free.trans (S := A)
  exact Module.Projective.of_split (s.restrictScalars R) (t.restrictScalars R)
    (by ext x; exact DFunLike.congr_fun hst x)

end

section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] (I : Ideal R) [I.IsMaximal] [Algebra R B] [Algebra A B] [Algebra (R ⧸ I) B]
  [IsScalarTower R A B] [IsScalarTower R (R ⧸ I) B] [Algebra.IsPushout R (R ⧸ I) A B]
  [Module.Free R A]
  {U V W : Type} [AddCommGroup U] [Module R U] [Module A U] [IsScalarTower R A U]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] [Module.Projective A V]
  [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W] [Module.Projective A W]

private theorem approximate_boundary_of_pushout (f : U →ₗ[A] V) (g : V →ₗ[A] W)
    (hgf : g.comp f = 0)
    (hex : Function.Exact (LinearMap.baseChange B f) (LinearMap.baseChange B g))
    (x : V) (hx : g x = 0) (r : ℕ) :
    ∃ y : U, x - f y ∈ (I.map (algebraMap R A)) ^ r • (⊤ : Submodule A V) := by
  letI : Module.Projective R V := projective_restrictScalars R A V
  letI : Module.Projective R W := projective_restrictScalars R A W
  have hgf' : (g.restrictScalars R).comp (f.restrictScalars R) = 0 := by
    ext y
    exact DFunLike.congr_fun hgf y
  obtain ⟨y, hy⟩ := approximate_boundary_of_exact_reduction I (f.restrictScalars R)
    (g.restrictScalars R) hgf' (exact_quotient_of_pushout I f g hex) x hx r
  refine ⟨y, ?_⟩
  rw [← Ideal.map_pow]
  change x - f y ∈ ((I ^ r).map (algebraMap R A) • (⊤ : Submodule A V)).restrictScalars R
  rw [Ideal.smul_restrictScalars]
  exact hy

end

private theorem projectiveSpaceMap_lft (n : ℕ) : LocallyOfFiniteType (projectiveSpaceMap n) := by
  let P := MvPolynomial (Fin (n + 1)) ℂ
  let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let c : ℂ →+* G 0 := (GradedRing.projZeroRingHom' G).comp MvPolynomial.C
  have hproj (z : P) (hz : z ∈ G 0) : GradedRing.projZeroRingHom G z = z := by
    rw [GradedRing.projZeroRingHom_apply]
    exact DirectSum.decompose_of_mem_same G hz
  have hc : Function.Surjective c := by
    intro ⟨z, hz⟩
    change z ∈ MvPolynomial.homogeneousSubmodule _ _ 0 at hz
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_range] at hz
    obtain ⟨b, hb⟩ := hz
    refine ⟨b, Subtype.ext ?_⟩
    change GradedRing.projZeroRingHom G (MvPolynomial.C b) = z
    have hC : MvPolynomial.C b = z := hb
    rw [hC]
    exact hproj z hz
  have hcomp : (algebraMap (G 0) P).comp c = algebraMap ℂ P := by
    apply RingHom.ext
    intro z
    change GradedRing.projZeroRingHom G (MvPolynomial.C z) = MvPolynomial.C z
    have hz : MvPolynomial.C z ∈ G 0 := by
      change MvPolynomial.C z ∈ MvPolynomial.homogeneousSubmodule _ _ 0
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_range]
      exact ⟨z, rfl⟩
    exact hproj _ hz
  letI : Algebra.FiniteType (G 0) P := by
    apply RingHom.finiteType_algebraMap.mp
    exact RingHom.FiniteType.of_comp_finiteType
      (hcomp ▸ RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ P))
  letI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom c)) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    exact RingHom.FiniteType.of_surjective c hc
  change LocallyOfFiniteType (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom c))
  infer_instance

private theorem maximal_algHom {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (M : Ideal A) [M.IsMaximal] :
    ∃ φ : A →ₐ[ℂ] ℂ, RingHom.ker φ.toRingHom = M := by
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  letI : Module.Finite ℂ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
  let e : ℂ ≃ₐ[ℂ] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ M))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M), ?_⟩
  ext a
  change e.symm (Ideal.Quotient.mk M a) = 0 ↔ a ∈ M
  rw [← (Ideal.Quotient.eq_zero_iff_mem : Ideal.Quotient.mk M a = 0 ↔ a ∈ M)]
  exact ⟨fun h => e.symm.injective (h.trans e.symm.map_zero.symm), fun h => h ▸ e.symm.map_zero⟩

private theorem variety_lft {X : Scheme.{0}} {p : X ⟶ ComplexSpec}
    (h : IsProjectiveVariety p) : LocallyOfFiniteType p := by
  obtain ⟨_, n, e, he, rfl⟩ := h
  letI := he
  letI := projectiveSpaceMap_lft n
  infer_instance

private theorem functionExact_extendScalars_at {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) {P : CochainComplex (ModuleCat.{0} A) ℤ} (j : ℤ)
    (h : (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).ExactAt j) :
    letI : Algebra A B := φ.toAlgebra
    Function.Exact (LinearMap.baseChange B ((P.sc j).f.hom))
      (LinearMap.baseChange B ((P.sc j).g.hom)) := by
  letI : Algebra A B := φ.toAlgebra
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((HomologicalComplex.exactAt_iff _ j).mp h)

private theorem approximation_of_fiber_model {R A B : Type} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] (I : Ideal R) [I.IsMaximal]
    [Algebra R B] [Algebra A B] [Algebra (R ⧸ I) B] [IsScalarTower R A B]
    [IsScalarTower R (R ⧸ I) B] [Algebra.IsPushout R (R ⧸ I) A B]
    [Module.Free R A] {P : CochainComplex (ModuleCat.{0} A) ℤ} (hP : DGProjective P) (j : ℤ)
    (hex : Function.Exact (LinearMap.baseChange B (P.sc j).f.hom)
      (LinearMap.baseChange B (P.sc j).g.hom)) :
    ∀ x : (P.sc j).X₂, (P.sc j).g x = 0 → ∀ r : ℕ,
      ∃ y : (P.sc j).X₁, x - (P.sc j).f y ∈
        (I.map (algebraMap R A)) ^ r • (⊤ : Submodule A (P.sc j).X₂) := by
  let S := P.sc j
  letI (T : ModuleCat.{0} A) : Module R T := Module.compHom T (algebraMap R A)
  letI (T : ModuleCat.{0} A) : IsScalarTower R A T :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module.Projective A S.X₂ := dgp_projective hP j
  letI : Module.Projective A S.X₃ := dgp_projective hP ((ComplexShape.up ℤ).next j)
  have hz : S.g.hom.comp S.f.hom = 0 := congrArg ModuleCat.Hom.hom S.zero
  exact approximate_boundary_of_pushout I S.f.hom S.g.hom hz hex

private noncomputable abbrev structureSections {X : Scheme.{0}} (p : X ⟶ ComplexSpec)
    (U : X.Opens) : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appLE ⊤ U (by simp)).hom

private theorem structureSections_finiteType {X : Scheme.{0}} (p : X ⟶ ComplexSpec)
    [LocallyOfFiniteType p] (U : X.Opens) (hU : IsAffineOpen U) :
    (structureSections p U).FiniteType := by
  apply RingHom.FiniteType.comp (p.finiteType_appLE (isAffineOpen_top _) hU (by simp))
  exact RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective

private theorem finiteType_pullback_structure {X Y : Scheme.{0}}
    (pX : X ⟶ ComplexSpec) (pY : Y ⟶ ComplexSpec)
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY] :
    LocallyOfFiniteType (pullback.fst pX pY ≫ pX) := by
  letI : LocallyOfFiniteType (pullback.fst pX pY) := inferInstance
  infer_instance

private theorem free_of_complex_pushout {R S A : Type} [CommRing R] [CommRing S]
    [CommRing A] [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ A] [Algebra R A] [Algebra S A]
    [IsScalarTower ℂ R A] [IsScalarTower ℂ S A] [Algebra.IsPushout ℂ R S A] :
    Module.Free R A := by
  let b := Module.Free.chooseBasis ℂ S
  exact Module.Free.of_basis ((b.baseChange R).map (Algebra.IsPushout.equiv ℂ R S A).toLinearEquiv)

private theorem ideal_of_complex_point {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℂ R] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A]
    (φ : A →ₐ[ℂ] ℂ) :
    let ψ := φ.comp (IsScalarTower.toAlgHom ℂ R A)
    let I := RingHom.ker ψ.toRingHom
    I.IsMaximal ∧ I.map (algebraMap R A) ≤ RingHom.ker φ.toRingHom ∧
      ∃ e : (R ⧸ I) ≃+* ℂ, e.toRingHom.comp (Ideal.Quotient.mk I) = ψ.toRingHom := by
  dsimp only
  let ψ := φ.comp (IsScalarTower.toAlgHom ℂ R A)
  change (RingHom.ker ψ.toRingHom).IsMaximal ∧ _ ∧ _
  have hψ : Function.Surjective ψ := fun x => ⟨algebraMap ℂ R x, ψ.commutes x⟩
  refine ⟨RingHom.ker_isMaximal_of_surjective _ hψ, ?_, ?_⟩
  · apply (Ideal.map_le_iff_le_comap).2
    exact le_rfl
  · refine ⟨RingHom.quotientKerEquivOfSurjective hψ, ?_⟩
    ext r
    rfl

private theorem structureSections_noetherian {X : Scheme.{0}} (p : X ⟶ ComplexSpec)
    [LocallyOfFiniteType p] (U : X.Opens) (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X, U) := by
  letI : Algebra ℂ Γ(X, U) := (structureSections p U).toAlgebra
  letI : Algebra.FiniteType ℂ Γ(X, U) := structureSections_finiteType p U hU
  exact Algebra.FiniteType.isNoetherianRing ℂ Γ(X, U)

private noncomputable abbrev rectangle {X Y : Scheme.{0}}
    (pX : X ⟶ ComplexSpec) (pY : Y ⟶ ComplexSpec) (U : X.Opens) (V : Y.Opens) :
    (pullback pX pY).Opens :=
  pullback.fst pX pY ⁻¹ᵁ U ⊓ pullback.snd pX pY ⁻¹ᵁ V

private theorem rectangle_affine {X Y : Scheme.{0}}
    (pX : X ⟶ ComplexSpec) (pY : Y ⟶ ComplexSpec) (U : X.Opens) (V : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (rectangle pX pY U V) := by
  haveI : IsAffine (⊤ : ComplexSpec.Opens).toScheme := isAffineOpen_top _
  haveI : IsAffine U.toScheme := hU
  haveI : IsAffine V.toScheme := hV
  have h := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback pX pY)
    (US := ⊤) (UT := V) (UX := U) (UY := rectangle pX pY U V) (by simp) (by simp) rfl
  exact .of_isIso h.isoPullback.hom

-- The affine rectangle has the section ring of a tensor product.
private theorem rectangle_pushout {X Y : Scheme.{0}}
    (pX : X ⟶ ComplexSpec) (pY : Y ⟶ ComplexSpec) (U : X.Opens) (V : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout (CommRingCat.ofHom (structureSections pX U))
      (CommRingCat.ofHom (structureSections pY V))
      ((pullback.fst pX pY).appLE U (rectangle pX pY U V) inf_le_left)
      ((pullback.snd pX pY).appLE V (rectangle pX pY U V) inf_le_right) := by
  have h := IsPullback.of_hasPullback pX pY
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  have hh := (isIso_pushoutSection_iff h (US := ⊤) (UX := U) (UT := V)
    (UY := rectangle pX pY U V) (by simp) (by simp) rfl).mp
      (isIso_pushoutSection_of_isAffineOpen h (by simp) (by simp) rfl
        (isAffineOpen_top ComplexSpec) hV hU)
  refine hh.of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
  · change pX.appLE ⊤ U _ ≫ 𝟙 _ = e.hom ≫ e.inv ≫ pX.appLE ⊤ U _
    rw [Iso.hom_inv_id_assoc, Category.comp_id]
  · change pY.appLE ⊤ V _ ≫ 𝟙 _ = e.hom ≫ e.inv ≫ pY.appLE ⊤ V _
    rw [Iso.hom_inv_id_assoc, Category.comp_id]

private theorem point_of_sectionMap {X : Scheme.{0}} (pX : X ⟶ ComplexSpec)
    (U : X.Opens) (hU : IsAffineOpen U) (ψ : Γ(X, U) →+* ℂ)
    (hψ : ψ.comp (structureSections pX U) = RingHom.id ℂ) :
    ∃ x : ComplexSpec ⟶ X, (x ≫ pX = 𝟙 ComplexSpec) ∧ ∃ hxU : ⊤ ≤ x ⁻¹ᵁ U,
      x.appLE U ⊤ hxU ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = CommRingCat.ofHom ψ := by
  let k := CommRingCat.of ℂ
  let u : ComplexSpec ⟶ U.toScheme := Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv
  let x := u ≫ U.ι
  have hu : ⊤ ≤ x ⁻¹ᵁ U := by
    simpa only [x, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top, le_refl]
  have happ : x.appLE U ⊤ hu ≫ (Scheme.ΓSpecIso k).hom = CommRingCat.ofHom ψ := by
    have hι : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
      simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    have hcomp := Scheme.Hom.appLE_comp_appLE u U.ι U ⊤ ⊤ (by simp) (by simp)
    change U.ι.appLE U ⊤ _ ≫ u.appTop = x.appLE U ⊤ hu at hcomp
    rw [← hcomp, hι]
    dsimp only [u]
    rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.ΓSpecIso_naturality]
    change (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Scheme.ΓSpecIso Γ(X, U)).hom ≫
      CommRingCat.ofHom ψ = CommRingCat.ofHom ψ
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨x, ?_, hu, happ⟩
  suffices h : ∀ f : ComplexSpec ⟶ ComplexSpec, f.appTop = 𝟙 _ → f = 𝟙 _ by
    apply h
    apply (cancel_mono (Scheme.ΓSpecIso k).hom).mp
    have hh := Scheme.Hom.appLE_comp_appLE x pX ⊤ U ⊤ (by simp) hu
    change pX.appLE ⊤ U _ ≫ x.appLE U ⊤ hu = (x ≫ pX).appTop at hh
    rw [Category.id_comp, ← hh, Category.assoc, happ]
    apply (cancel_epi (Scheme.ΓSpecIso k).inv).mp
    rw [Iso.inv_hom_id, ← Category.assoc]
    exact CommRingCat.hom_ext hψ
  intro f hf
  obtain ⟨g, rfl⟩ := Scheme.Spec.map_surjective f
  change Spec.map g.unop = 𝟙 _
  have hg := Scheme.ΓSpecIso_naturality g.unop
  change (Spec.map g.unop).appTop = 𝟙 _ at hf
  rw [hf, Category.id_comp] at hg
  have hg' : g.unop = 𝟙 k := by
    apply (cancel_epi (Scheme.ΓSpecIso k).hom).mp
    simpa using hg.symm
  simp [hg', k]

private theorem fiber_square {X Y : Scheme.{0}} {pX : X ⟶ ComplexSpec}
    (pY : Y ⟶ ComplexSpec) {x : ComplexSpec ⟶ X} (hx : x ≫ pX = 𝟙 ComplexSpec) :
    IsPullback (fiberInclusion pY hx) pY (pullback.fst pX pY) x := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback pX pY).flip
  · have hh : IsPullback (𝟙 Y) pY pY (𝟙 ComplexSpec) := IsPullback.of_id_snd.flip
    simpa only [fiberInclusion, pullback.lift_snd, hx] using hh
  · exact pullback.lift_fst _ _ _

private theorem fiber_pushout {X Y : Scheme.{0}} {pX : X ⟶ ComplexSpec}
    (pY : Y ⟶ ComplexSpec) {x : ComplexSpec ⟶ X} (hx : x ≫ pX = 𝟙 ComplexSpec)
    (U : X.Opens) (hU : IsAffineOpen U) (W : (pullback pX pY).Opens) (hW : IsAffineOpen W)
    (hWU : W ≤ pullback.fst pX pY ⁻¹ᵁ U) (hxU : ⊤ ≤ x ⁻¹ᵁ U)
    (ψ : Γ(X, U) →+* ℂ)
    (hψ : x.appLE U ⊤ hxU ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = CommRingCat.ofHom ψ) :
    IsPushout (CommRingCat.ofHom ψ) ((pullback.fst pX pY).appLE U W hWU)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (pY.appLE ⊤ (fiberInclusion pY hx ⁻¹ᵁ W) (by simp)))
      ((fiberInclusion pY hx).app W) := by
  have h := (fiber_square pY hx).flip
  have hw : fiberInclusion pY hx ⁻¹ᵁ W = pY ⁻¹ᵁ ⊤ ⊓ fiberInclusion pY hx ⁻¹ᵁ W := by simp
  have hh := (isIso_pushoutSection_iff h hWU hxU hw).mp
      (isIso_pushoutSection_of_isAffineOpen h hWU hxU hw hU hW (isAffineOpen_top ComplexSpec))
  refine hh.of_iso (.refl _) (Scheme.ΓSpecIso _) (.refl _) (.refl _) ?_ (by simp) ?_ ?_
  · simpa using hψ
  · simp [Category.assoc]
  · simp only [Scheme.Hom.appLE_eq_app, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem rectangle_sections_exact {X Y : Scheme.{0}}
    (pX : X ⟶ ComplexSpec) (pY : Y ⟶ ComplexSpec)
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (F : CochainComplex (pullback pX pY).Modules ℤ) (m n j : ℤ) (hj : j < m ∨ n < j)
    (hrange : ∀ (x : ComplexSpec ⟶ X) (hx : x ≫ pX = 𝟙 ComplexSpec),
      DerivedRestrictionInRange (fiberInclusion pY hx) F m n)
    (U : X.Opens) (V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hfinite : Module.Finite Γ(pullback pX pY, rectangle pX pY U V)
      Γ(F.X j, rectangle pX pY U V)) :
    (sectionsComplex (rectangle pX pY U V) F).ExactAt j := by
  let W := rectangle pX pY U V
  let p := pullback.fst pX pY ≫ pX
  let R := Γ(X, U)
  let S := Γ(Y, V)
  let A := Γ(pullback pX pY, W)
  let rA := (pullback.fst pX pY).appLE U W inf_le_left
  let sA := (pullback.snd pX pY).appLE V W inf_le_right
  have hW := rectangle_affine pX pY U V hU hV
  letI : LocallyOfFiniteType p := finiteType_pullback_structure pX pY
  letI : Algebra ℂ R := (structureSections pX U).toAlgebra
  letI : Algebra ℂ S := (structureSections pY V).toAlgebra
  letI : Algebra R A := rA.hom.toAlgebra
  letI : Algebra S A := sA.hom.toAlgebra
  letI : Algebra ℂ A := (structureSections p W).toAlgebra
  have hrect := rectangle_pushout pX pY U V hU hV
  have hR : CommRingCat.ofHom (structureSections p W) =
      CommRingCat.ofHom (structureSections pX U) ≫ rA := by
    let e := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    change e ≫ (pullback.fst pX pY ≫ pX).appLE ⊤ W _ =
      (e ≫ pX.appLE ⊤ U _) ≫ (pullback.fst pX pY).appLE U W inf_le_left
    rw [Category.assoc]
    exact congrArg (fun k : Γ(ComplexSpec, ⊤) ⟶ A => e ≫ k)
      (Scheme.Hom.appLE_comp_appLE (pullback.fst pX pY) pX ⊤ U W
        (by simp) inf_le_left).symm
  letI : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hR)
  letI : IsScalarTower ℂ S A := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (hR.trans hrect.w))
  letI : Algebra.IsPushout ℂ R S A := CommRingCat.isPushout_iff_isPushout.mp hrect
  letI : Module.Free R A := free_of_complex_pushout (S := S)
  letI : IsNoetherianRing A := structureSections_noetherian p W hW
  letI : Algebra.FiniteType ℂ A := structureSections_finiteType p W hW
  let T := sectionsComplex W F
  letI : Module.Finite A (T.sc j).X₂ := hfinite
  apply (HomologicalComplex.exactAt_iff T j).mpr
  apply exact_of_local_approximation
  intro M hM
  letI := hM
  obtain ⟨φ, hφ⟩ := maximal_algHom M
  let ψ := φ.comp (IsScalarTower.toAlgHom ℂ R A)
  let I := RingHom.ker ψ.toRingHom
  obtain ⟨hI, hle, e, he⟩ := ideal_of_complex_point (R := R) φ
  letI : I.IsMaximal := hI
  have hψ : ψ.toRingHom.comp (structureSections pX U) = RingHom.id ℂ := by
    ext c
    exact ψ.commutes c
  obtain ⟨x, hx, hxU, hxψ⟩ := point_of_sectionMap pX U hU ψ.toRingHom hψ
  let i := fiberInclusion pY hx
  have hbase := fiber_pushout pY hx U hU W hW inf_le_left hxU ψ.toRingHom hxψ
  let B := Γ(Y, i ⁻¹ᵁ W)
  let cB : CommRingCat.of ℂ ⟶ B :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ pY.appLE ⊤ (i ⁻¹ᵁ W) (by simp)
  let e' := e.toCommRingCatIso
  let qB := e'.hom ≫ cB
  have hquot : IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) rA qB (i.app W) := by
    refine hbase.of_iso' (.refl _) e' (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]
      exact CommRingCat.hom_ext he.symm
    · change 𝟙 _ ≫ rA = rA ≫ 𝟙 _
      simp
    · change qB = qB ≫ 𝟙 _
      exact (Category.comp_id qB).symm
    · change 𝟙 _ ≫ i.app W = i.app W ≫ 𝟙 _
      simp
  letI : Algebra A B := (i.app W).hom.toAlgebra
  letI : Algebra R B := (rA ≫ i.app W).hom.toAlgebra
  letI : Algebra (R ⧸ I) B := qB.hom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hquot.w.symm)
  letI : Algebra.IsPushout R (R ⧸ I) A B := CommRingCat.isPushout_iff_isPushout.mp hquot
  obtain ⟨P, q, hq, hP, _, hvan⟩ := hrange x hx W hW
  letI := hq
  have hex := functionExact_extendScalars_at (i.app W).hom j
    ((HomologicalComplex.exactAt_iff_isZero_homology _ j).mpr (hvan j hj))
  exact ⟨I.map (algebraMap R A), hφ ▸ hle, P.sc j, (HomologicalComplex.shortComplexFunctor _ _ j).map q,
    (quasiIsoAt_iff q j).mp inferInstance, approximation_of_fiber_model I hP j hex⟩

open TopologicalSpace Opposite

private theorem finite_spec_of_generators {R : CommRingCat.{0}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (G : M.GeneratingSections) [G.IsFiniteType] :
    Module.Finite R Γ(M, ⊤) := by
  let eM := @asIso _ _ _ _ M.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  let eF := tildeFinsupp (R := R) G.I
  let f : (tilde.functor R).obj (ModuleCat.of R (G.I →₀ R)) ⟶
      (tilde.functor R).obj (moduleSpecΓFunctor.obj M) :=
    eF.hom ≫ G.π ≫ eM.inv
  let f' := (tilde.functor R).preimage f
  have h' : Epi ((tilde.functor R).map f') := by
    dsimp only [f']
    rw [Functor.map_preimage]
    dsimp only [f]
    letI : Epi G.π := G.epi
    letI : IsSplitEpi eF.hom := ⟨⟨⟨eF.inv, eF.inv_hom_id⟩⟩⟩
    letI : IsSplitEpi eM.inv := ⟨⟨⟨eM.hom, eM.hom_inv_id⟩⟩⟩
    have hF : Epi eF.hom := IsSplitEpi.epi eF.hom
    have hM : Epi eM.inv := IsSplitEpi.epi eM.inv
    have hG : Epi (G.π ≫ eM.inv) := @epi_comp _ _ _ _ _ G.π G.epi eM.inv hM
    exact @epi_comp _ _ _ _ _ eF.hom hF (G.π ≫ eM.inv) hG
  letI : Epi f' := Functor.epi_of_epi_map (tilde.functor R) h'
  letI : Finite G.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  letI : Module.Finite R ↑(ModuleCat.of R (G.I →₀ R)) :=
    inferInstanceAs (Module.Finite R (G.I →₀ R))
  exact Module.Finite.of_surjective f'.hom ((ModuleCat.epi_iff_surjective f').mp inferInstance)

private theorem finite_sections_openImmersion {X Y : Scheme.{0}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (V : Y.Opens)
    [Module.Finite Γ(Y, V) Γ(M.restrict f, V)] :
    Module.Finite Γ(X, f ''ᵁ V) Γ(M, f ''ᵁ V) := by
  let e := M.restrictAppIso f V
  let h : Γ(M.restrict f, V) →ₛₗ[(f.appIso V).inv.hom] Γ(M, f ''ᵁ V) :=
    { toAddHom := e.hom.hom.toAddHom
      map_smul' := by
        intro r x
        exact Scheme.Modules.smul_restrictAppIso_hom_apply f M V r x }
  exact Module.Finite.of_surjective h (ConcreteCategory.bijective_of_isIso e.hom).surjective

-- Refine the local generator cover by principal opens and descend finite generation.
private theorem finite_sections_overSpec {X : Scheme.{0}} {R : CommRingCat.{0}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    Module.Finite R Γ(M.restrict f, ⊤) := by
  obtain ⟨G, hG⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI := hG
  let t : Set R := {r | ∃ i : G.I, PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ G.X i}
  have ht : Ideal.span t = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    refine top_unique fun x hx => ?_
    have hc : IsOpenCover G.X := (Opens.coversTop_iff _ _).mp G.coversTop
    obtain ⟨i, hi⟩ := hc.exists_mem (f x)
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hx', hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
        (show x ∈ f ⁻¹ᵁ G.X i from hi) (f ⁻¹ᵁ G.X i).2
    exact Opens.mem_iSup.mpr ⟨r, Opens.mem_iSup.mpr ⟨⟨i, hle⟩, hx'⟩⟩
  let N := M.restrict f
  letI : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing N).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)
  let D (r : t) : (Spec R).Opens := PrimeSpectrum.basicOpen r.val
  let l (r : t) : Γ(N, ⊤) →ₗ[R] Γ(N, D r) :=
    ((modulesSpecToSheaf.obj N).obj.map (D r).leTop.op).hom
  letI (r : t) : Algebra R Γ(Spec R, D r) :=
    @IsAffineOpen.instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpens R (D r)
  letI (r : t) : IsLocalization.Away r.val Γ(Spec R, D r) :=
    @IsAffineOpen.instAwayCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpensBasicOpen R r.val
  letI (r : t) : IsScalarTower R Γ(Spec R, D r) Γ(N, D r) :=
    @Scheme.Modules.instIsScalarTowerCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpensCarrierAbPresheaf R N (D r)
  refine Module.Finite.of_localizationSpan' t ht (Mₚ := fun r => Γ(N, D r))
    (Rₚ := fun r => Γ(Spec R, D r)) l (h₂ := fun r => hloc r.val) ?_
  intro r
  obtain ⟨i, hi⟩ := r.property
  let L := CommRingCat.of (Localization.Away r.val)
  let B : Spec L ⟶ (D r).toScheme := (basicOpenIsoSpecAway r.val).inv
  let U : X.Opens := G.X i
  let u := f.resLE U (D r) hi
  have hu : u ≫ U.ι = (D r).ι ≫ f := Scheme.Hom.resLE_comp_ι f hi
  letI : IsOpenImmersion (u ≫ U.ι) :=
    hu.symm ▸ (inferInstance : IsOpenImmersion ((D r).ι ≫ f))
  letI : IsOpenImmersion u := IsOpenImmersion.of_comp u U.ι
  let v : Spec L ⟶ Spec R := B ≫ (D r).ι
  let E := (Scheme.Modules.overEquiv (G.X i)).functor ⋙ Scheme.Modules.restrictFunctor (B ≫ u)
  let e : SheafOfModules.overFunctor X.ringCatSheaf (G.X i) ⋙ E ≅
      Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.restrictFunctor v :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
      (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (by
        change (B ≫ u) ≫ U.ι = v ≫ f
        exact (Category.assoc B u U.ι).trans
          ((congrArg (fun g : (D r).toScheme ⟶ X => B ≫ g) hu).trans
            (Category.assoc B (D r).ι f).symm)) ≪≫
      Scheme.Modules.restrictFunctorComp _ _
  have hE : PreservesColimitsOfSize.{0, 0} E := by
    dsimp only [E]
    letI : (Scheme.Modules.restrictFunctor (B ≫ u)).IsLeftAdjoint :=
      (Scheme.Modules.restrictAdjunction (B ≫ u)).isLeftAdjoint
    exact preservesColimitsOfSize_shrink.{0, 0, 0, 0, 0, 0, 1, 1} _
  let H := @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _
    (G.generators i) E hE (Scheme.Modules.restrictUnitIso (B ≫ u)).symm
  let H' := (SheafOfModules.GeneratingSections.equivOfIso (e.app M)) H
  letI : H'.IsFiniteType := ⟨(hG.isFiniteType i).finite⟩
  letI : (N.restrict v).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor v N
  letI : Algebra L Γ(Spec L, ⊤) :=
    @IsAffineOpen.instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpens L ⊤
  letI : Module L Γ(N.restrict v, ⊤) :=
    @Scheme.Modules.instModuleCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecAbPresheafOp L (N.restrict v) ⊤
  letI : IsScalarTower L Γ(Spec L, ⊤) Γ(N.restrict v, ⊤) :=
    @Scheme.Modules.instIsScalarTowerCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpensCarrierAbPresheaf
      L (N.restrict v) ⊤
  letI : Module.Finite L Γ(N.restrict v, ⊤) :=
    finite_spec_of_generators (R := L) (N.restrict v) H'
  letI : Module.Finite Γ(Spec L, ⊤) Γ(N.restrict v, ⊤) :=
    Module.Finite.of_restrictScalars_finite L _ _
  have hfin := finite_sections_openImmersion v N ⊤
  have hv : v ''ᵁ ⊤ = D r := by
    simp [v, Scheme.Hom.comp_image, B]
  exact Eq.mp (congrArg (fun W : (Spec R).Opens => Module.Finite Γ(Spec R, W) Γ(N, W)) hv) hfin

private theorem finite_sections_affine {X : Scheme.{0}} (M : X.Modules)
    [M.IsFinitePresentation] (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) Γ(M, U) := by
  let e := hU.isoSpec
  let f : Spec Γ(X, U) ⟶ X := e.inv ≫ U.ι
  letI : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  letI : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  haveI : Module.Finite Γ(X,U) Γ(M.restrict f, ⊤) := finite_sections_overSpec f M
  letI : Module.Finite Γ(Spec Γ(X, U), ⊤) Γ(M.restrict f, ⊤) :=
    Module.Finite.of_restrictScalars_finite Γ(X, U) _ _
  have hfin := finite_sections_openImmersion f M ⊤
  have hf : f ''ᵁ ⊤ = U := by simp [f, Scheme.Hom.comp_image, e]
  exact Eq.mp (congrArg (fun W : X.Opens => Module.Finite Γ(X, W) Γ(M, W)) hf) hfin

private abbrev sectionsExact {X : Scheme.{0}} (S : ShortComplex X.Modules) (U : X.Opens) : Prop :=
  Function.Exact (S.f.val.app (op U)) (S.g.val.app (op U))

private theorem spec_sectionsExact_basicOpen {R : CommRingCat.{0}}
    (S : ShortComplex (Spec R).Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h : sectionsExact S ⊤) (r : R) : sectionsExact S (PrimeSpectrum.basicOpen r) := by
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let K := modulesSpecToSheaf (R := R)
  let l (M : (Spec R).Modules) := ((K.obj M).obj.map D.leTop.op).hom
  have loc (M : (Spec R).Modules) [M.IsQuasicoherent] :
      IsLocalizedModule.Away r (l M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M) r
  letI := loc S.X₁
  letI := loc S.X₂
  letI := loc S.X₃
  let s := Submonoid.powers r
  let atOpen {M N : (Spec R).Modules} (f : M ⟶ N) (U : (Spec R).Opens) :=
    ((K.map f).hom.app (op U)).hom
  have hmap {M N : (Spec R).Modules} [IsLocalizedModule s (l M)] [IsLocalizedModule s (l N)]
      (f : M ⟶ N) : IsLocalizedModule.map s (l M) (l N) (atOpen f ⊤) = atOpen f D := by
    apply IsLocalizedModule.ext s (l M) (IsLocalizedModule.map_units (l N))
    rw [IsLocalizedModule.map_comp]
    ext x
    exact (PresheafOfModules.naturality_apply f.val D.leTop.op x).symm
  have e := IsLocalizedModule.map_exact s (l S.X₁) (l S.X₂) (l S.X₃)
    (atOpen S.f ⊤) (atOpen S.g ⊤) h
  rw [hmap S.f, hmap S.g] at e
  exact e

private theorem restrict_sectionsExact {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (S : ShortComplex Y.Modules) (U : X.Opens) :
    sectionsExact (S.map (Scheme.Modules.restrictFunctor f)) U ↔ sectionsExact S (f ''ᵁ U) := by
  rfl

private theorem local_sectionsExact {X : Scheme.{0}} (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ IsAffineOpen W ∧ sectionsExact S W) :
    ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ sectionsExact S V := by
  intro U x hx
  obtain ⟨W, hxW, hW, he⟩ := h x
  let R := Γ(X, W)
  let f : Spec R ⟶ X := hW.isoSpec.inv ≫ W.ι
  have htop : f ''ᵁ ⊤ = W := by simp [f, Scheme.Hom.comp_image]
  have hRange : f.opensRange = W := (f.image_top_eq_opensRange).symm.trans htop
  have hxRange : x ∈ f.opensRange := hRange.symm ▸ hxW
  obtain ⟨y, rfl⟩ := (show x ∈ Set.range f from hxRange)
  let T := S.map (Scheme.Modules.restrictFunctor f)
  letI : T.X₁.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f S.X₁
  letI : T.X₂.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f S.X₂
  letI : T.X₃.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f S.X₃
  have ht : sectionsExact T ⊤ := (restrict_sectionsExact f S ⊤).mpr (htop.symm ▸ he)
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hyr, hrU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show y ∈ f ⁻¹ᵁ U from hx) (f ⁻¹ᵁ U).2
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  exact ⟨f ''ᵁ D, (f.image_mono hrU).trans (f.image_preimage_le U),
    f.apply_mem_image_iff.mpr hyr,
    (restrict_sectionsExact f S D).mp (spec_sectionsExact_basicOpen T ht r)⟩

-- Local lifts of cycles suffice because morphisms of sheaves agree locally.
private theorem exact_of_local_sections {X : Scheme.{0}} (S : ShortComplex X.Modules)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ sectionsExact S V) :
    S.Exact := by
  apply S.exact_iff_epi_toCycles.mpr
  constructor
  intro M a b hab
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  ext z
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x hx
  obtain ⟨V, hVU, hxV, he⟩ := h O.unop x hx
  let k : O ⟶ op V := (homOfLE hVU).op
  let t := S.cycles.val.map k z
  let E := SheafOfModules.evaluation (R := X.ringCatSheaf) (op V)
  letI : PreservesLimitsOfShape WalkingCospan E :=
    SheafOfModules.evaluationPreservesLimitsOfShape WalkingCospan X.ringCatSheaf (op V)
  letI : E.PreservesMonomorphisms :=
    CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape E
  have hi : Mono S.iCycles := Fork.IsLimit.mono S.cyclesIsKernel
  have hg : S.g.val.app (op V) (S.iCycles.val.app (op V) t) = 0 := by
    change (E.map (S.iCycles ≫ S.g)) t = 0
    exact congrArg (fun q : S.cycles ⟶ S.X₃ => E.map q t) S.iCycles_g
  obtain ⟨w, hw⟩ := (he _).mp hg
  have hl : S.toCycles.val.app (op V) w = t := by
    apply (ModuleCat.mono_iff_injective (E.map S.iCycles)).mp
      (@Functor.map_mono _ _ _ _ E _ _ _ S.iCycles hi)
    change E.map (S.toCycles ≫ S.iCycles) w = _
    exact (congrArg (fun q : S.X₁ ⟶ S.X₂ => E.map q w) S.toCycles_i).trans hw
  refine ⟨V, hVU, hxV, ?_⟩
  change M.val.map k (a.val.app O z) = M.val.map k (b.val.app O z)
  rw [← PresheafOfModules.naturality_apply a.val k,
    ← PresheafOfModules.naturality_apply b.val k]
  change a.val.app (op V) t = b.val.app (op V) t
  rw [← hl]
  exact CategoryTheory.congr_fun (congrArg (fun f => E.map f) hab) w

theorem OMA.solution : type_of% @OMA.S_mo_326963.main := by
  intro X Y pX pY hpX hpY _ F hF hfib
  letI : LocallyOfFiniteType pX := variety_lft hpX
  letI : LocallyOfFiniteType pY := variety_lft hpY
  letI (k : ℤ) : (F.X k).IsFinitePresentation := hF k
  obtain ⟨m, n, hrange⟩ := hfib
  refine ⟨m, n, fun j hj => (F.exactAt_iff_isZero_homology j).mp ?_⟩
  apply (F.exactAt_iff j).mpr
  let S := F.sc j
  letI : S.X₁.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (F.X ((ComplexShape.up ℤ).prev j))
  letI : S.X₂.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (F.X j)
  letI : S.X₃.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (F.X ((ComplexShape.up ℤ).next j))
  apply exact_of_local_sections S
  apply local_sectionsExact S
  intro z
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pullback.fst pX pY z)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pullback.snd pX pY z)) isOpen_univ
  let W := rectangle pX pY U V
  have hW := rectangle_affine pX pY U V hU hV
  refine ⟨W, ⟨hzU, hzV⟩, hW, ?_⟩
  have hfin := finite_sections_affine (F.X j) W hW
  have hex := rectangle_sections_exact pX pY F m n j hj hrange U V hU hV hfin
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((HomologicalComplex.exactAt_iff _ j).mp hex)
