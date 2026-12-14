import OMAStatements.S_mo_157120

/-
Crux. For every commutative local ring A and every commutative Noetherian local
A-algebra R with local structure map, every commutative A-algebra T, and every
surjective A-algebra homomorphism g : R → T, assume R and T are flat over A.
For every surjective ring homomorphism q : R → F to a commutative ring F with
kernel the extended maximal ideal of A, and every nonzerodivisor d in F such
that (ker g).map q = (d), there exists a nonzerodivisor f in R such that
q(f) = d and ker g = (f).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OMA.S_mo_157120
open scoped TensorProduct BigOperators

universe u

/-! Flat quotients and lifting a regular equation. -/

private lemma ker_smul_top {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Flat A N]
    (g : M →ₗ[A] N) (hg : Function.Surjective g) (P : Ideal A)
    (x : LinearMap.ker g) :
    (x : M) ∈ P • (⊤ : Submodule A M) ↔ x ∈ P • (⊤ : Submodule A (LinearMap.ker g)) := by
  -- The flat quotient preserves the injection after reduction modulo P.
  let i := (LinearMap.ker g).subtype
  have hi : Function.Injective (i.lTensor (A ⧸ P)) :=
    LinearMap.lTensor_injective_of_exact_of_flat g hg i
      (LinearMap.ker g).subtype_injective (LinearMap.exact_subtype_ker_map g) _
  simp only [← Submodule.Quotient.mk_eq_zero, ← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => hi (by simpa [i] using h), fun h => by
    simpa [i] using congrArg (i.lTensor (A ⧸ P)) h⟩

private lemma flat_ker {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Flat A M] [Module.Flat A N] (g : M →ₗ[A] N) (hg : Function.Surjective g) :
    Module.Flat A (LinearMap.ker g) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro L L' _ _ _ _ f hf
  let i := (LinearMap.ker g).subtype
  have hi : Function.Injective (i.lTensor L) :=
    LinearMap.lTensor_injective_of_exact_of_flat g hg i
      (LinearMap.ker g).subtype_injective (LinearMap.exact_subtype_ker_map g) _
  have h := (Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf).comp hi
  have hcomm : (i.lTensor L').comp (f.rTensor (LinearMap.ker g)) =
      (f.rTensor M).comp (i.lTensor L) := TensorProduct.ext' (fun _ _ => rfl)
  apply Function.Injective.of_comp (f := i.lTensor L')
  change Function.Injective ⇑((i.lTensor L').comp (f.rTensor (LinearMap.ker g)))
  rw [hcomm]
  exact h

private lemma inf_eq_mul_of_flat {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] [Module.Flat A M]
    (g : R →ₗ[A] M) (hg : Function.Surjective g) (I : Ideal R)
    (hI : I.restrictScalars A = LinearMap.ker g) (P : Ideal A) :
    I ⊓ P.map (algebraMap A R) = P.map (algebraMap A R) * I := by
  apply le_antisymm _ (le_inf Ideal.mul_le_right Ideal.mul_le_left)
  intro x hx
  have hxI : x ∈ LinearMap.ker g := hI ▸ hx.1
  have hxP : x ∈ P • (⊤ : Submodule A R) := by
    rw [Ideal.smul_top_eq_map]
    exact hx.2
  have hx' := (ker_smul_top g hg P ⟨x, hxI⟩).mp hxP
  have hsub := Submodule.mem_map_of_mem (f := (LinearMap.ker g).subtype) hx'
  change x ∈ Submodule.map (LinearMap.ker g).subtype (P • ⊤) at hsub
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, ← hI,
    ← Ideal.smul_restrictScalars] at hsub
  exact hsub

private lemma lift_equation {A R T F : Type*} [CommRing A] [IsLocalRing A]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    [CommRing T] [Algebra A T] [Module.Flat A T] [CommRing F]
    (g : R →ₐ[A] T) (hg : Function.Surjective g) (q : R →+* F)
    (hq : Function.Surjective q)
    (hqker : RingHom.ker q = (IsLocalRing.maximalIdeal A).map (algebraMap A R))
    (d : F) (hd : d ∈ nonZeroDivisors F)
    (hgen : (RingHom.ker g.toRingHom).map q = Ideal.span {d}) :
    ∃ f : R, f ∈ nonZeroDivisors R ∧ q f = d ∧ RingHom.ker g.toRingHom = Ideal.span {f} := by
  let I := RingHom.ker g.toRingHom
  let P := IsLocalRing.maximalIdeal A
  let J := P.map (algebraMap A R)
  have hJ : J ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.map_maximalIdeal_le _
  have hdI : d ∈ I.map q := hgen.symm ▸ Ideal.subset_span (Set.mem_singleton d)
  obtain ⟨f, hfI, hfd⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hdI
  have hspan : I = Ideal.span {f} := by
    apply le_antisymm _ (Ideal.span_le.mpr (by simpa using hfI))
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I) hJ
    intro x hx
    have hqx := Ideal.mem_map_of_mem q hx
    rw [hgen] at hqx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hqx
    obtain ⟨b, rfl⟩ := hq a
    have hy : x - b * f ∈ I ⊓ J := by
      refine ⟨I.sub_mem hx (I.mul_mem_left b hfI), ?_⟩
      change x - b * f ∈ P.map (algebraMap A R)
      rw [← hqker]
      change q (x - b * f) = 0
      rw [map_sub, map_mul, hfd, ← ha, smul_eq_mul, sub_self]
    rw [inf_eq_mul_of_flat g.toLinearMap hg I rfl P] at hy
    refine Submodule.mem_sup.mpr ⟨b * f, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      x - b * f, hy, by abel⟩
  refine ⟨f, ?_, hfd, hspan⟩
  -- The principal ideal is flat over A. Reduce the annihilator of f and apply Nakayama.
  let l : R →ₗ[R] R := (LinearMap.mul R R).flip f
  let K : Ideal R := LinearMap.ker l
  have hrl : LinearMap.range l = I := by
    rw [hspan]
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    rfl
  letI : Module.Flat A (LinearMap.ker g.toLinearMap) := flat_ker g.toLinearMap hg
  have hflat : Module.Flat A ((LinearMap.range l).restrictScalars A) := by
    have h : I.restrictScalars A = LinearMap.ker g.toLinearMap := rfl
    rw [hrl, h]
    infer_instance
  letI : Module.Flat A (LinearMap.range l) := hflat
  let l' := l.rangeRestrict.restrictScalars A
  have hl' : Function.Surjective l' := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hKl' : K.restrictScalars A = LinearMap.ker l' := by
    dsimp only [l', K]
    rw [LinearMap.ker_restrictScalars, LinearMap.ker_rangeRestrict]
  have hK : K ≤ J := by
    intro x hx
    have hx' : x * f = 0 := hx
    change x ∈ P.map (algebraMap A R)
    rw [← hqker]
    change q x = 0
    apply (mem_nonZeroDivisors_iff_right.mp hd) (q x)
    rw [← hfd, ← map_mul, hx', map_zero]
  have hKeq : K = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J K (IsNoetherian.noetherian K) _ hJ
    rw [Ideal.smul_eq_mul, ← inf_eq_mul_of_flat l' hl' K hKl' P]
    exact le_inf le_rfl hK
  exact mem_nonZeroDivisors_iff_right.mpr fun x hx => show x ∈ (⊥ : Ideal R) from hKeq ▸ (show x ∈ K from hx)

private lemma reduce_equation {A R T F : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [CommRing T] [Algebra A T] [Module.Flat A T] [CommRing F]
    (g : R →ₐ[A] T) (hg : Function.Surjective g) (q : R →+* F)
    (hq : Function.Surjective q) (P : Ideal A)
    (hqker : RingHom.ker q = P.map (algebraMap A R))
    (f : R) (hf : f ∈ nonZeroDivisors R)
    (hgen : RingHom.ker g.toRingHom = Ideal.span {f}) : q f ∈ nonZeroDivisors F := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨y, rfl⟩ := hq x
  have hy : y * f ∈ RingHom.ker g.toRingHom ⊓ P.map (algebraMap A R) := by
    refine ⟨?_, ?_⟩
    · rw [hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change y * f ∈ P.map (algebraMap A R)
      rw [← hqker]
      change q (y * f) = 0
      rw [map_mul, hx]
  rw [inf_eq_mul_of_flat g.toLinearMap hg _ rfl P, hgen, ← hqker] at hy
  obtain ⟨z, hz, hz'⟩ := Ideal.mem_mul_span_singleton.mp hy
  have hzy : z = y := sub_eq_zero.mp <| mem_nonZeroDivisors_iff_right.mp hf _ <| by
    rw [sub_mul, hz', sub_self]
  change q z = 0 at hz
  exact hzy ▸ hz

/-! Stalks of scheme-theoretic fibers. -/

private lemma spec_stalkCongr {X : Scheme.{u}} {x y : X} (h : x = y) :
    Spec.map (X.presheaf.stalkCongr (.of_eq h)).hom ≫ X.fromSpecStalk x = X.fromSpecStalk y := by
  subst y
  simp

private lemma spec_map_injective {R S : CommRingCat.{u}} {f g : R ⟶ S}
    (h : Spec.map f = Spec.map g) : f = g := by
  exact Quiver.Hom.op_inj (Scheme.Spec.map_injective h)

private lemma fiber_stalk_kernel {X B : Scheme.{u}} (p : X ⟶ B) (b : B) (x : p.fiber b)
    (h : b = p (p.fiberι b x)) :
    RingHom.ker ((p.fiberι b).stalkMap x).hom =
      (maximalIdeal (B.presheaf.stalk b)).map
        ((B.presheaf.stalkCongr (.of_eq h)).hom ≫ p.stalkMap (p.fiberι b x)).hom := by
  let z := p.fiberι b x
  let A := B.presheaf.stalk b
  let R := X.presheaf.stalk z
  let a : A ⟶ R := (B.presheaf.stalkCongr (.of_eq h)).hom ≫ p.stalkMap z
  let i := (p.fiberι b).stalkMap x
  let J := (maximalIdeal A).map a.hom
  have ha : Spec.map a ≫ B.fromSpecStalk b = X.fromSpecStalk z ≫ p := by
    dsimp only [a]
    rw [Spec.map_comp_assoc, spec_stalkCongr h, Scheme.SpecMap_stalkMap_fromSpecStalk]
  change RingHom.ker i.hom = J
  apply le_antisymm
  · -- The local quotient maps to the fiber and its closed point maps to x.
    let q : R ⟶ CommRingCat.of (R ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
    let q' : B.residueField b ⟶ CommRingCat.of (R ⧸ J) :=
      CommRingCat.ofHom (Ideal.quotientMap J a.hom Ideal.le_comap_map)
    have hq' : B.residue b ≫ q' = a ≫ q := rfl
    haveI : IsLocalHom a.hom := by dsimp only [a]; infer_instance
    haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
      ((IsLocalRing.map_maximalIdeal_le a.hom).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
    haveI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' q.hom Ideal.Quotient.mk_surjective
    haveI : IsLocalHom q.hom := IsLocalHom.of_surjective q.hom Ideal.Quotient.mk_surjective
    let l : Spec (CommRingCat.of (R ⧸ J)) ⟶ p.fiber b := pullback.lift
      (Spec.map q ≫ X.fromSpecStalk z) (Spec.map q') (by
        rw [Category.assoc, ← ha, ← Spec.map_comp_assoc, ← hq',
          Spec.map_comp_assoc, Scheme.fromSpecResidueField])
    have hl : l ≫ p.fiberι b = Spec.map q ≫ X.fromSpecStalk z := pullback.lift_fst ..
    have hx : x = l (closedPoint (R ⧸ J)) := by
      apply (p.fiberι b).isEmbedding.injective
      change z = _
      change z = (l ≫ p.fiberι b) (closedPoint (R ⧸ J))
      rw [hl]
      change z = X.fromSpecStalk z (Spec.map q (closedPoint (R ⧸ J)))
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    let r := ((p.fiber b).presheaf.stalkCongr (.of_eq hx)).hom ≫ Scheme.stalkClosedPointTo l
    have hr : Spec.map r ≫ (p.fiber b).fromSpecStalk x = l := by
      dsimp only [r]
      rw [Spec.map_comp_assoc, spec_stalkCongr hx, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    have hqi : i ≫ r = q := by
      apply spec_map_injective
      apply (cancel_mono (X.fromSpecStalk z)).mp
      rw [Spec.map_comp_assoc, show Spec.map i ≫ X.fromSpecStalk z =
        (p.fiber b).fromSpecStalk x ≫ p.fiberι b from Scheme.SpecMap_stalkMap_fromSpecStalk _,
        ← Category.assoc, hr, hl]
    intro y hy
    have hy' : i.hom y = 0 := hy
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q.hom y = 0
    rw [← hqi]
    change r.hom (i.hom y) = 0
    rw [hy', map_zero]
  · let l := (p.fiber b).fromSpecStalk x ≫ p.fiberToSpecResidueField b
    let r : B.residueField b ⟶ (p.fiber b).presheaf.stalk x :=
      (Spec.fullyFaithful.preimage l).unop
    have hr : Spec.map r = l := Spec.fullyFaithful.map_preimage l
    have he : a ≫ i = B.residue b ≫ r := by
      apply spec_map_injective
      apply (cancel_mono (B.fromSpecStalk b)).mp
      rw [Spec.map_comp_assoc, ha, ← Category.assoc,
        show Spec.map i ≫ X.fromSpecStalk z = (p.fiber b).fromSpecStalk x ≫ p.fiberι b from
          Scheme.SpecMap_stalkMap_fromSpecStalk (p.fiberι b),
        Category.assoc, p.fiber_fac, Spec.map_comp_assoc, ← Scheme.fromSpecResidueField, hr]
      exact (Category.assoc _ _ _).symm
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    change i.hom (a.hom y) = 0
    change (a ≫ i).hom y = 0
    rw [he]
    change r.hom ((B.residue b).hom y) = 0
    rw [show (B.residue b).hom y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact map_zero r.hom

private noncomputable def base_stalk {B X : Scheme.{u}} (p : X ⟶ B) (b : B) (z : X)
    (h : b = p z) : B.presheaf.stalk b ⟶ X.presheaf.stalk z :=
  (B.presheaf.stalkCongr (.of_eq h)).hom ≫ p.stalkMap z

private lemma spec_base_stalk {B X : Scheme.{u}} (p : X ⟶ B) (b : B) (z : X)
    (h : b = p z) :
    Spec.map (base_stalk p b z h) ≫ B.fromSpecStalk b = X.fromSpecStalk z ≫ p := by
  rw [base_stalk, Spec.map_comp_assoc, spec_stalkCongr h, Scheme.SpecMap_stalkMap_fromSpecStalk]

private lemma base_stalk_flat {B X : Scheme.{u}} (p : X ⟶ B) [Flat p] (b : B) (z : X)
    (h : b = p z) : (base_stalk p b z h).hom.Flat := by
  subst b
  simpa [base_stalk] using Flat.stalkMap p z

private lemma fiber_point {B X : Scheme.{u}} (p : X ⟶ B) (b : B) (x : p.fiber b) :
    b = p (p.fiberι b x) := by
  have h : p.fiberι b x ∈ Set.range (p.fiberι b) := Set.mem_range_self x
  rw [p.range_fiberι b] at h
  exact h.symm

private lemma fiber_embedding_comp {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    (i : C ⟶ X) (h : i ≫ pX = pC) (b : B) :
    fiberEmbedding i h b ≫ pX.fiberι b = pC.fiberι b ≫ i := pullback.lift_fst ..

private lemma fiber_embedding_point {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    (i : C ⟶ X) (h : i ≫ pX = pC) (b : B) (x : pC.fiber b) :
    i (pC.fiberι b x) = pX.fiberι b (fiberEmbedding i h b x) := by
  exact congrArg (fun f : pC.fiber b ⟶ X => f x) (fiber_embedding_comp i h b).symm

private noncomputable def fiber_stalk {B X : Scheme.{u}} (p : X ⟶ B) (b : B)
    (x : p.fiber b) (z : X) (h : z = p.fiberι b x) :
    X.presheaf.stalk z ⟶ (p.fiber b).presheaf.stalk x :=
  (X.presheaf.stalkCongr (.of_eq h)).hom ≫ (p.fiberι b).stalkMap x

private lemma spec_fiber_stalk {B X : Scheme.{u}} (p : X ⟶ B) (b : B)
    (x : p.fiber b) (z : X) (h : z = p.fiberι b x) :
    Spec.map (fiber_stalk p b x z h) ≫ X.fromSpecStalk z =
      (p.fiber b).fromSpecStalk x ≫ p.fiberι b := by
  rw [fiber_stalk, Spec.map_comp_assoc, spec_stalkCongr h, Scheme.SpecMap_stalkMap_fromSpecStalk]

private lemma fiber_stalk_surj {B X : Scheme.{u}} (p : X ⟶ B) (b : B)
    (x : p.fiber b) (z : X) (h : z = p.fiberι b x) :
    Function.Surjective (fiber_stalk p b x z h).hom := by
  subst z
  simpa [fiber_stalk] using (p.fiberι b).stalkMap_surjective x

private lemma fiber_stalk_ker {B X : Scheme.{u}} (p : X ⟶ B) (b : B)
    (x : p.fiber b) (z : X) (h : z = p.fiberι b x) (h' : b = p z) :
    RingHom.ker (fiber_stalk p b x z h).hom =
      (maximalIdeal (B.presheaf.stalk b)).map (base_stalk p b z h').hom := by
  subst z
  simpa [fiber_stalk, base_stalk] using fiber_stalk_kernel p b x h'

private lemma fiber_stalk_germ {B X : Scheme.{u}} (p : X ⟶ B) (b : B)
    (x : p.fiber b) (z : X) (h : z = p.fiberι b x)
    (U : X.Opens) (s : Γ(X, U)) (hz : z ∈ U) (hx : x ∈ p.fiberι b ⁻¹ᵁ U) :
    (fiber_stalk p b x z h).hom (X.presheaf.germ U z hz s) =
      (p.fiber b).presheaf.germ (p.fiberι b ⁻¹ᵁ U) x hx ((p.fiberι b).app U s) := by
  subst z
  simpa [fiber_stalk] using Scheme.Hom.germ_stalkMap_apply (p.fiberι b) U x hx s

private lemma ker_of_surj_square {R T F E : Type*}
    [CommRing R] [CommRing T] [CommRing F] [CommRing E]
    (g : R →+* T) (q : R →+* F) (r : T →+* E) (g' : F →+* E)
    (hg : Function.Surjective g) (hq : Function.Surjective q)
    (hcomm : g'.comp q = r.comp g)
    (hker : RingHom.ker r = (RingHom.ker q).map g) :
    RingHom.ker g' = (RingHom.ker g).map q := by
  have hcomm' (x : R) : g' (q x) = r (g x) := RingHom.congr_fun hcomm x
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hq y
    have hx : g x ∈ RingHom.ker r := by
      change r (g x) = 0
      rw [← hcomm']
      exact hy
    rw [hker] at hx
    obtain ⟨j, hj, hjx⟩ := (Ideal.mem_map_iff_of_surjective g hg).mp hx
    apply (Ideal.mem_map_iff_of_surjective q hq).mpr
    have hj' : q j = 0 := hj
    refine ⟨x - j, ?_, by rw [map_sub, hj', sub_zero]⟩
    change g (x - j) = 0
    rw [map_sub, hjx, sub_self]
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hy
    have hx' : g x = 0 := hx
    change g' (q x) = 0
    rw [hcomm', hx', map_zero]

private lemma base_stalk_comp {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    (i : C ⟶ X) (h : i ≫ pX = pC) (b : B) (c : C)
    (hX : b = pX (i c)) (hC : b = pC c) :
    base_stalk pX b (i c) hX ≫ i.stalkMap c = base_stalk pC b c hC := by
  apply spec_map_injective
  apply (cancel_mono (B.fromSpecStalk b)).mp
  rw [Spec.map_comp_assoc, spec_base_stalk, ← Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, h, spec_base_stalk]

private lemma fiber_stalk_comp {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    (i : C ⟶ X) (h : i ≫ pX = pC) (b : B) (x : pC.fiber b) :
    fiber_stalk pX b (fiberEmbedding i h b x) (i (pC.fiberι b x))
        (fiber_embedding_point i h b x) ≫ (fiberEmbedding i h b).stalkMap x =
      i.stalkMap (pC.fiberι b x) ≫ (pC.fiberι b).stalkMap x := by
  apply spec_map_injective
  apply (cancel_mono (X.fromSpecStalk (i (pC.fiberι b x)))).mp
  rw [Spec.map_comp_assoc, spec_fiber_stalk, ← Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, fiber_embedding_comp,
    Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]

private lemma fiber_kernel_map {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    (i : C ⟶ X) [IsClosedImmersion i] (h : i ≫ pX = pC) (b : B) (x : pC.fiber b) :
    RingHom.ker ((fiberEmbedding i h b).stalkMap x).hom =
      (RingHom.ker (i.stalkMap (pC.fiberι b x)).hom).map
        (fiber_stalk pX b (fiberEmbedding i h b x) (i (pC.fiberι b x))
          (fiber_embedding_point i h b x)).hom := by
  let c := pC.fiberι b x
  let y := fiberEmbedding i h b x
  have hz : i c = pX.fiberι b y := fiber_embedding_point i h b x
  have hC : b = pC c := fiber_point pC b x
  have hX : b = pX (i c) := hz ▸ fiber_point pX b y
  let q := fiber_stalk pX b y (i c) hz
  let r := fiber_stalk pC b x c rfl
  have hr : r = (pC.fiberι b).stalkMap x := by simp [r, fiber_stalk, c]
  let g := i.stalkMap c
  let g' := (fiberEmbedding i h b).stalkMap x
  change RingHom.ker g'.hom = (RingHom.ker g.hom).map q.hom
  refine ker_of_surj_square g.hom q.hom r.hom g'.hom (i.stalkMap_surjective c)
    (fiber_stalk_surj pX b y (i c) hz) ?_ ?_
  · change (q ≫ g').hom = (g ≫ r).hom
    rw [hr]
    exact congrArg CommRingCat.Hom.hom (fiber_stalk_comp i h b x)
  · rw [fiber_stalk_ker pC b x c rfl hC, fiber_stalk_ker pX b y (i c) hz hX, Ideal.map_map]
    change _ = (maximalIdeal (B.presheaf.stalk b)).map (base_stalk pX b (i c) hX ≫ g).hom
    rw [base_stalk_comp i h b c hX hC]

private lemma fiber_range_iff {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    (i : C ⟶ X) (h : i ≫ pX = pC) (b : B) (y : pX.fiber b) :
    y ∈ Set.range (fiberEmbedding i h b) ↔ pX.fiberι b y ∈ Set.range i := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨pC.fiberι b x, fiber_embedding_point i h b x⟩
  · rintro ⟨c, hc⟩
    have hc' : c ∈ Set.range (pC.fiberι b) := by
      rw [pC.range_fiberι b]
      change pC c = b
      rw [← h]
      change pX (i c) = b
      rw [hc]
      exact (fiber_point pX b y).symm
    obtain ⟨x, rfl⟩ := hc'
    exact ⟨x, (pX.fiberι b).isEmbedding.injective
      ((fiber_embedding_point i h b x).symm.trans hc)⟩

/-! Spreading a stalk equation to an affine neighborhood. -/

private lemma affine_stalk_kernel {X C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i]
    (W : X.Opens) (hW : IsAffineOpen W) (c : C) (hc : i c ∈ W) :
    RingHom.ker (i.stalkMap c).hom =
      (RingHom.ker (i.app W).hom).map (X.presheaf.germ W (i c) hc).hom := by
  let V := i ⁻¹ᵁ W
  have hV : IsAffineOpen V := hW.preimage i
  have hc' : c ∈ V := hc
  letI := X.presheaf.algebra_section_stalk ⟨i c, hc⟩
  letI := C.presheaf.algebra_section_stalk ⟨c, hc'⟩
  let M := (hW.primeIdealOf ⟨i c, hc⟩).asIdeal.primeCompl
  let N := (hV.primeIdealOf ⟨c, hc'⟩).asIdeal.primeCompl
  letI : IsLocalization M (X.presheaf.stalk (i c)) := hW.isLocalization_stalk ⟨i c, hc⟩
  letI : IsLocalization N (C.presheaf.stalk c) := hV.isLocalization_stalk ⟨c, hc'⟩
  let g := (i.app W).hom
  have hp := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE W hW V hV le_rfl hc')
  rw [i.appLE_eq_app] at hp
  have hmem (s : Γ(X, W)) : g s ∈ N ↔ s ∈ M := by
    change (g s ∉ (hV.primeIdealOf ⟨c, hc'⟩).asIdeal) ↔
      s ∉ (hW.primeIdealOf ⟨i c, hc⟩).asIdeal
    rw [← hp]
    rfl
  have hN : Submonoid.map g M = N := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hmem s).mpr hs
    · intro ht
      obtain ⟨s, rfl⟩ := i.app_surjective W hW t
      exact ⟨s, (hmem s).mp ht, rfl⟩
  have he : (i.stalkMap c).hom = IsLocalization.map (C.presheaf.stalk c) g
      (hN.symm ▸ M.le_comap_map) := by
    apply IsLocalization.ringHom_ext M
    ext s
    change (i.stalkMap c) (X.presheaf.germ W (i c) hc s) =
      IsLocalization.map (C.presheaf.stalk c) g (hN.symm ▸ M.le_comap_map)
        (algebraMap Γ(X, W) (X.presheaf.stalk (i c)) s)
    rw [Scheme.Hom.germ_stalkMap_apply, IsLocalization.map_eq]
    rfl
  rw [he, IsLocalization.ker_map _ _ hN]
  rfl

private lemma spread_equation {X C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] (c : C) (f : X.presheaf.stalk (i c))
    (hf : f ∈ nonZeroDivisors (X.presheaf.stalk (i c)))
    (hgen : RingHom.ker (i.stalkMap c).hom = Ideal.span {f}) :
    ∃ U : X.Opens, i c ∈ U ∧ CutOutByOneEquation i U := by
  classical
  obtain ⟨W, hc, hW, hinj⟩ := X.exists_germ_injective (i c)
  let R := Γ(X, W)
  let I := RingHom.ker (i.app W).hom
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  letI := X.presheaf.algebra_section_stalk ⟨i c, hc⟩
  let M := (hW.primeIdealOf ⟨i c, hc⟩).asIdeal.primeCompl
  letI : IsLocalization M (X.presheaf.stalk (i c)) := hW.isLocalization_stalk ⟨i c, hc⟩
  let a := algebraMap R (X.presheaf.stalk (i c))
  have hI : I.map a = Ideal.span {f} := (affine_stalk_kernel i W hW c hc).symm.trans hgen
  obtain ⟨⟨⟨s, hs⟩, d⟩, hsd⟩ := (IsLocalization.mem_map_algebraMap_iff M
    (X.presheaf.stalk (i c))).mp (show f ∈ I.map a from hI ▸ Ideal.subset_span (Set.mem_singleton f))
  change f * a d = a s at hsd
  have hsreg : s ∈ nonZeroDivisors R := by
    apply mem_nonZeroDivisors_of_injective (f := a) hinj
    rw [← hsd]
    exact mul_mem hf (IsLocalization.map_units (X.presheaf.stalk (i c)) d).mem_nonZeroDivisors
  have hEq : I.map a = (Ideal.span {s}).map a := by
    rw [hI, Ideal.map_span, Set.image_singleton, ← hsd,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units (X.presheaf.stalk (i c)) d)]
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg R).mp ‹IsNoetherianRing R› I
  have hSI : (S : Set R) ⊆ I := hS ▸ Ideal.subset_span
  have hden (r : S) : ∃ m : M, (m : R) * r ∈ Ideal.span ({s} : Set R) := by
    have hr := Ideal.mem_map_of_mem a (hSI r.2)
    rw [hEq] at hr
    obtain ⟨m, hm, hmr⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M
      (X.presheaf.stalk (i c)) _ _).mp hr
    exact ⟨⟨m, hm⟩, hmr⟩
  choose den hden using hden
  -- Inverting the product of the denominators makes the section generate the ideal.
  let t : M := S.attach.prod den
  have ht (r : S) : (t : R) * r ∈ Ideal.span ({s} : Set R) := by
    have hd : (den r : R) ∣ (t : R) := by
      change _ ∣ ((S.attach.prod den : M) : R)
      rw [Submonoid.coe_finsetProd]
      exact Finset.dvd_prod_of_mem _ (S.mem_attach r)
    obtain ⟨m, hm⟩ := hd
    rw [hm, mul_comm (den r : R) m, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hden r)
  let U := X.basicOpen (t : R)
  have hUW : U ≤ W := X.basicOpen_le _
  have hcU : i c ∈ U :=
    (X.mem_basicOpen _ _ hc).mpr (IsLocalization.map_units (X.presheaf.stalk (i c)) t)
  let s' : Γ(X, U) := X.presheaf.map (homOfLE hUW).op s
  have hgerm (y : X) (hy : y ∈ U) :
      X.presheaf.germ U y hy s' = X.presheaf.germ W y (hUW hy) s := by
    exact X.presheaf.germ_res_apply _ _ _ s
  have hspan (y : X) (hy : y ∈ U) :
      I.map (X.presheaf.germ W y (hUW hy)).hom =
        Ideal.span {X.presheaf.germ W y (hUW hy) s} := by
    let a' := (X.presheaf.germ W y (hUW hy)).hom
    have hu : IsUnit (a' t) := (X.mem_basicOpen _ _ (hUW hy)).mp hy
    change I.map a' = Ideal.span {a' s}
    apply le_antisymm
    · rw [← hS, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨r, hr, rfl⟩
      apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
      rw [← map_mul]
      have h := Ideal.mem_map_of_mem a' (ht ⟨r, hr⟩)
      rwa [Ideal.map_span, Set.image_singleton] at h
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem a' hs))
  refine ⟨U, hcU, s', ?_, ?_⟩
  · intro y hy
    rw [hgerm y hy]
    have hunit := X.mem_basicOpen s' y hy
    rw [hgerm y hy] at hunit
    rw [hunit]
    letI := X.presheaf.algebra_section_stalk ⟨y, hUW hy⟩
    let M' := (hW.primeIdealOf ⟨y, hUW hy⟩).asIdeal.primeCompl
    letI : IsLocalization M' (X.presheaf.stalk y) := hW.isLocalization_stalk ⟨y, hUW hy⟩
    refine ⟨IsLocalization.nonZeroDivisors_le_comap M' (X.presheaf.stalk y) hsreg, ?_⟩
    have hrange : y ∈ Set.range i ↔ y ∈ X.zeroLocus (I : Set R) := by
      have hsupport := Scheme.IdealSheafData.mem_support_iff_of_mem
        (I := i.ker) (U := ⟨W, hW⟩) (hUW hy)
      rw [show y ∈ i.ker.support ↔ y ∈ Set.range i by
        change y ∈ (i.ker.support : Set X) ↔ _
        rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq],
        i.ker_apply] at hsupport
      exact hsupport
    rw [hrange, X.mem_zeroLocus_iff]
    constructor
    · intro h
      exact fun hu => h s hs ((X.mem_basicOpen s y (hUW hy)).mpr hu)
    · intro h r hr hru
      have hm := Ideal.mem_map_of_mem (X.presheaf.germ W y (hUW hy)).hom hr
      rw [hspan y hy] at hm
      obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp hm
      exact h (isUnit_of_dvd_unit ⟨a', ha'⟩ ((X.mem_basicOpen r y (hUW hy)).mp hru))
  · intro c' hc'
    rw [hgerm _ hc', affine_stalk_kernel i W hW c' (hUW hc'), hspan _ hc']

/-! Restricting the ambient equation to each fiber. -/

private def alg_hom_of_comp {A R T : CommRingCat.{u}} (a : A ⟶ R) (a' : A ⟶ T)
    (g : R ⟶ T) (h : a ≫ g = a') :
    letI := a.hom.toAlgebra
    letI := a'.hom.toAlgebra
    R →ₐ[A] T := by
  letI := a.hom.toAlgebra
  letI := a'.hom.toAlgebra
  exact { g.hom with commutes' := fun x => RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) x }

private lemma lift_at_fiber {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    [Flat pX] [Flat pC] [IsLocallyNoetherian X] (i : C ⟶ X) [IsClosedImmersion i]
    (h : i ≫ pX = pC) (b : B) (x : pC.fiber b)
    (d : (pX.fiber b).presheaf.stalk (fiberEmbedding i h b x))
    (hd : d ∈ nonZeroDivisors ((pX.fiber b).presheaf.stalk (fiberEmbedding i h b x)))
    (hgen : RingHom.ker ((fiberEmbedding i h b).stalkMap x).hom = Ideal.span {d}) :
    ∃ f : X.presheaf.stalk (i (pC.fiberι b x)),
      f ∈ nonZeroDivisors (X.presheaf.stalk (i (pC.fiberι b x))) ∧
        RingHom.ker (i.stalkMap (pC.fiberι b x)).hom = Ideal.span {f} := by
  let c := pC.fiberι b x
  let z := i c
  let y := fiberEmbedding i h b x
  have hz : z = pX.fiberι b y := fiber_embedding_point i h b x
  have hX : b = pX z := hz ▸ fiber_point pX b y
  have hC : b = pC c := fiber_point pC b x
  let a := base_stalk pX b z hX
  let a' := base_stalk pC b c hC
  letI := a.hom.toAlgebra
  letI := a'.hom.toAlgebra
  haveI : Module.Flat (B.presheaf.stalk b) (X.presheaf.stalk z) := base_stalk_flat pX b z hX
  haveI : Module.Flat (B.presheaf.stalk b) (C.presheaf.stalk c) := base_stalk_flat pC b c hC
  haveI : IsLocalHom (algebraMap (B.presheaf.stalk b) (X.presheaf.stalk z)) := by
    change IsLocalHom a.hom
    dsimp only [a, base_stalk]
    infer_instance
  let g := alg_hom_of_comp a a' (i.stalkMap c) (base_stalk_comp i h b c hX hC)
  let q := (fiber_stalk pX b y z hz).hom
  have hq := fiber_stalk_surj pX b y z hz
  have hker := fiber_stalk_ker pX b y z hz hX
  have hmap : (RingHom.ker g.toRingHom).map q = Ideal.span {d} :=
    (fiber_kernel_map i h b x).symm.trans hgen
  obtain ⟨f, hf, _, hfgen⟩ := lift_equation g (i.stalkMap_surjective c) q hq hker d hd hmap
  exact ⟨f, hf, hfgen⟩

private lemma reduce_at_fiber {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B}
    [Flat pC] (i : C ⟶ X) [IsClosedImmersion i] (h : i ≫ pX = pC)
    (b : B) (x : pC.fiber b) (f : X.presheaf.stalk (i (pC.fiberι b x)))
    (hf : f ∈ nonZeroDivisors (X.presheaf.stalk (i (pC.fiberι b x))))
    (hgen : RingHom.ker (i.stalkMap (pC.fiberι b x)).hom = Ideal.span {f}) :
    let q := (fiber_stalk pX b (fiberEmbedding i h b x) (i (pC.fiberι b x))
      (fiber_embedding_point i h b x)).hom
    q f ∈ nonZeroDivisors ((pX.fiber b).presheaf.stalk (fiberEmbedding i h b x)) ∧
      RingHom.ker ((fiberEmbedding i h b).stalkMap x).hom = Ideal.span {q f} := by
  let c := pC.fiberι b x
  let z := i c
  let y := fiberEmbedding i h b x
  have hz : z = pX.fiberι b y := fiber_embedding_point i h b x
  have hX : b = pX z := hz ▸ fiber_point pX b y
  have hC : b = pC c := fiber_point pC b x
  let a := base_stalk pX b z hX
  let a' := base_stalk pC b c hC
  letI := a.hom.toAlgebra
  letI := a'.hom.toAlgebra
  haveI : Module.Flat (B.presheaf.stalk b) (C.presheaf.stalk c) := base_stalk_flat pC b c hC
  let g := alg_hom_of_comp a a' (i.stalkMap c) (base_stalk_comp i h b c hX hC)
  let q := (fiber_stalk pX b y z hz).hom
  change q f ∈ nonZeroDivisors _ ∧ RingHom.ker ((fiberEmbedding i h b).stalkMap x).hom = _
  refine ⟨reduce_equation g (i.stalkMap_surjective c) q (fiber_stalk_surj pX b y z hz)
    (maximalIdeal (B.presheaf.stalk b)) (fiber_stalk_ker pX b y z hz hX) f hf hgen, ?_⟩
  rw [fiber_kernel_map i h b x, hgen, Ideal.map_span, Set.image_singleton]

private lemma equation_on_fiber {B X C : Scheme.{u}} {pX : X ⟶ B} {pC : C ⟶ B} [Flat pC]
    (i : C ⟶ X) [IsClosedImmersion i] (h : i ≫ pX = pC) (b : B) (U : X.Opens)
    (hU : CutOutByOneEquation i U) :
    CutOutByOneEquation (fiberEmbedding i h b) (pX.fiberι b ⁻¹ᵁ U) := by
  classical
  obtain ⟨s, hs, hgen⟩ := hU
  let V := pX.fiberι b ⁻¹ᵁ U
  let s' : Γ(pX.fiber b, V) := (pX.fiberι b).app U s
  have hunit (y : pX.fiber b) (hy : y ∈ V) :
      y ∈ (pX.fiber b).basicOpen s' ↔ pX.fiberι b y ∈ X.basicOpen s := by
    have hy' : pX.fiberι b y ∈ U := hy
    rw [(pX.fiber b).mem_basicOpen s' y hy, X.mem_basicOpen s (pX.fiberι b y) hy']
    rw [← Scheme.Hom.germ_stalkMap_apply (pX.fiberι b) U y hy' s]
    exact isUnit_map_iff ((pX.fiberι b).stalkMap y).hom _
  have hdata (x : pC.fiber b) (hx : fiberEmbedding i h b x ∈ V) :
      (pX.fiber b).presheaf.germ V (fiberEmbedding i h b x) hx s' ∈
          nonZeroDivisors ((pX.fiber b).presheaf.stalk (fiberEmbedding i h b x)) ∧
        RingHom.ker ((fiberEmbedding i h b).stalkMap x).hom =
          Ideal.span {(pX.fiber b).presheaf.germ V (fiberEmbedding i h b x) hx s'} := by
    let c := pC.fiberι b x
    let y := fiberEmbedding i h b x
    have hz : i c = pX.fiberι b y := fiber_embedding_point i h b x
    have hx' : i c ∈ U := hz ▸ (show pX.fiberι b y ∈ U from hx)
    let f := X.presheaf.germ U (i c) hx' s
    have he := reduce_at_fiber i h b x f (hs _ hx').1 (hgen c hx')
    dsimp only at he
    rw [fiber_stalk_germ pX b y (i c) hz U s hx' hx] at he
    exact he
  refine ⟨s', ?_, fun x hx => (hdata x hx).2⟩
  intro y hy
  have hy' : pX.fiberι b y ∈ U := hy
  have hvanish : y ∈ Set.range (fiberEmbedding i h b) ↔
      y ∉ (pX.fiber b).basicOpen s' :=
    (fiber_range_iff i h b y).trans ((hs _ hy').2.trans (not_congr (hunit y hy).symm))
  refine ⟨?_, hvanish⟩
  by_cases hmem : y ∈ Set.range (fiberEmbedding i h b)
  · obtain ⟨x, rfl⟩ := hmem
    exact (hdata x hy).1
  · have hu : y ∈ (pX.fiber b).basicOpen s' := by
      by_contra hn
      exact hmem (hvanish.mpr hn)
    exact ((pX.fiber b).mem_basicOpen s' y hy |>.mp hu).mem_nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_157120.main := by
  intro k _ B X C pB hpB pX hpX _ pC hpC _ j hj hjX i hi h b x _ V hx hV
  letI : Smooth pB := hpB
  letI : SmoothOfRelativeDimension 2 pX := hpX
  letI : Smooth pX := SmoothOfRelativeDimension.smooth 2 pX
  letI : Flat pC := hpC
  letI : IsClosedImmersion i := hi
  letI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian pB
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pX
  obtain ⟨s, hs, hgen⟩ := hV
  let d := (pX.fiber b).presheaf.germ V (fiberEmbedding i h b x) hx s
  obtain ⟨f, hf, hfgen⟩ := lift_at_fiber i h b x d (hs _ hx).1 (hgen x hx)
  obtain ⟨U, hU, hgenU⟩ := spread_equation i (pC.fiberι b x) f hf hfgen
  refine ⟨U, ?_, fun b' _ => equation_on_fiber i h b' U hgenU⟩
  exact fiber_embedding_point i h b x ▸ hU

