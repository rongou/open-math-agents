import OMAStatements.S_mo_366399
import Mathlib

universe u

namespace OMA.W2668
open TensorProduct


theorem factor_surj {R : Type*} [Ring R] {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (g : X →ₗ[R] Y) (hg : Function.Surjective g) (p : X →ₗ[R] Z)
    (h : ∀ x, g x = 0 → p x = 0) : ∃ w : Y →ₗ[R] Z, ∀ x, w (g x) = p x := by
  have key : ∀ x x', g x = g x' → p x = p x' := by
    intro x x' hx
    have h1 : p (x - x') = 0 := h _ (by rw [map_sub, hx, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  refine ⟨{ toFun := fun y => p (Function.surjInv hg y), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro y y'
    rw [← map_add]
    apply key
    rw [map_add, Function.surjInv_eq hg, Function.surjInv_eq hg, Function.surjInv_eq hg]
  · intro r y
    rw [RingHom.id_apply, ← map_smul]
    apply key
    rw [map_smul, Function.surjInv_eq hg, Function.surjInv_eq hg]
  · intro x
    exact key _ _ (Function.surjInv_eq hg _)

section key
variable {A : Type u} [CommRing A] {P : Type u} [AddCommGroup P] [Module A P]

theorem exists_sigma0 (e : P)
    (hpure : ∀ (X : Type u) [AddCommGroup X] [Module A X],
      Function.Injective (fun x : X => e ⊗ₜ[A] x)) :
    ∃ σ₀ : CharacterModule A →ₗ[A] CharacterModule P, ∀ (χ : CharacterModule A) (a : A),
      σ₀ χ (a • e) = χ a := by
  let η : CharacterModule A →ₗ[A] P ⊗[A] CharacterModule A :=
    TensorProduct.mk A P (CharacterModule A) e
  have hη : Function.Injective η := hpure (CharacterModule A)
  let ev : CharacterModule (CharacterModule A) :=
    AddMonoidHom.mk' (fun χ : CharacterModule A => χ 1) (fun _ _ => rfl)
  obtain ⟨τ, hτ⟩ := CharacterModule.dual_surjective_of_injective η hη ev
  have hτ' : ∀ χ : CharacterModule A, τ (e ⊗ₜ[A] χ) = χ 1 := fun χ => DFunLike.congr_fun hτ χ
  refine ⟨CharacterModule.curry
    (CharacterModule.dual (TensorProduct.comm A (CharacterModule A) P).toLinearMap τ), ?_⟩
  intro χ a
  change τ ((a • e) ⊗ₜ[A] χ) = χ a
  rw [TensorProduct.smul_tmul, hτ']
  change χ (a • (1 : A)) = χ a
  rw [smul_eq_mul, mul_one]

/-- `x ↦ (a ↦ χ (a • x))` -/
noncomputable def star {X : Type*} [AddCommGroup X] [Module A X] :
    CharacterModule X →ₗ[A] (X →ₗ[A] CharacterModule A) :=
  CharacterModule.curry ∘ₗ CharacterModule.dual (TensorProduct.rid A X).toLinearMap

theorem star_apply {X : Type*} [AddCommGroup X] [Module A X] (χ : CharacterModule X) (x : X)
    (a : A) : star χ x a = χ (a • x) := rfl

noncomputable def sig (σ₀ : CharacterModule A →ₗ[A] CharacterModule P)
    (X : Type*) [AddCommGroup X] [Module A X] :
    CharacterModule X →ₗ[A] CharacterModule (P ⊗[A] X) :=
  CharacterModule.dual (TensorProduct.comm A P X).toLinearMap ∘ₗ CharacterModule.uncurry ∘ₗ
    LinearMap.compRight A σ₀ ∘ₗ star

theorem sig_apply (σ₀ : CharacterModule A →ₗ[A] CharacterModule P)
    (X : Type*) [AddCommGroup X] [Module A X] (χ : CharacterModule X) (p : P) (x : X) :
    sig σ₀ X χ (p ⊗ₜ[A] x) = σ₀ (star χ x) p := rfl

theorem char_exact {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (d : M →ₗ[A] N) (χ : CharacterModule M)
    (h : CharacterModule.dual (LinearMap.ker d).subtype χ = 0) :
    ∃ θ : CharacterModule N, CharacterModule.dual d θ = χ := by
  have hk : ∀ m, d m = 0 → χ m = 0 := by
    intro m hm
    exact DFunLike.congr_fun h (⟨m, hm⟩ : LinearMap.ker d)
  have hsurj : Function.Surjective d.rangeRestrict := d.surjective_rangeRestrict
  let χ₀ : M →ₗ[ℤ] AddCircle (1 : ℚ) := (show M →+ AddCircle (1 : ℚ) from χ).toIntLinearMap
  obtain ⟨w, hw⟩ := factor_surj (d.rangeRestrict.restrictScalars ℤ) hsurj χ₀ (by
    intro m hm
    apply hk
    have := congrArg Subtype.val hm
    exact this)
  let w' : CharacterModule (LinearMap.range d) := w.toAddMonoidHom
  obtain ⟨θ, hθ⟩ := CharacterModule.dual_surjective_of_injective (LinearMap.range d).subtype
    Subtype.val_injective w'
  refine ⟨θ, ?_⟩
  ext m
  have := DFunLike.congr_fun hθ (d.rangeRestrict m)
  change θ (d m) = χ m
  exact this.trans (hw m)

theorem key {σ₀ : CharacterModule A →ₗ[A] CharacterModule P} {e : P}
    (hσ₀ : ∀ (χ : CharacterModule A) (a : A), σ₀ χ (a • e) = χ a)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (d : M →ₗ[A] N) (t : P ⊗[A] N →ₗ[A] P ⊗[A] M)
    (ht : ∀ y, d.lTensor P (t (d.lTensor P y)) = d.lTensor P y) :
    Function.Injective ((LinearMap.ker d).subtype.lTensor P) ∧
    ∀ y, d.lTensor P y = 0 → ∃ z, (LinearMap.ker d).subtype.lTensor P z = y := by
  set i := (LinearMap.ker d).subtype with hi
  let ρM : CharacterModule (P ⊗[A] M) →ₗ[A] CharacterModule M :=
    CharacterModule.dual (TensorProduct.mk A P M e)
  let ρN : CharacterModule (P ⊗[A] N) →ₗ[A] CharacterModule N :=
    CharacterModule.dual (TensorProduct.mk A P N e)
  let v : CharacterModule M →ₗ[A] CharacterModule N := ρN ∘ₗ CharacterModule.dual t ∘ₗ sig σ₀ M
  have h1 : ∀ χ : CharacterModule N, ρN (sig σ₀ N χ) = χ := by
    intro χ
    ext x
    change sig σ₀ N χ (e ⊗ₜ[A] x) = χ x
    rw [sig_apply]
    have := hσ₀ (star χ x) 1
    rw [one_smul] at this
    rw [this, star_apply, one_smul]
  have h2 : ∀ (χ : CharacterModule N) (z : P ⊗[A] M),
      sig σ₀ M (CharacterModule.dual d χ) z = sig σ₀ N χ (d.lTensor P z) := by
    intro χ z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul p m =>
      rw [LinearMap.lTensor_tmul, sig_apply, sig_apply]
      have : star (A := A) (CharacterModule.dual (R := A) d χ) m = star (A := A) χ (d m) := by
        ext a
        change χ (d (a • m)) = χ (a • d m)
        rw [map_smul]
      rw [this]
    | add z1 z2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
  have h3 : ∀ (ψ : CharacterModule (P ⊗[A] N)) (m : M),
      ψ (d.lTensor P (e ⊗ₜ[A] m)) = ρN ψ (d m) := fun ψ m => rfl
  have hp : ∀ χ : CharacterModule N,
      CharacterModule.dual d χ - CharacterModule.dual d (v (CharacterModule.dual d χ)) = 0 := by
    intro χ
    rw [sub_eq_zero]
    ext m
    change χ (d m) = sig σ₀ M (CharacterModule.dual d χ) (t (d.lTensor P (e ⊗ₜ[A] m)))
    rw [h2, ht]
    have := DFunLike.congr_fun (h1 χ) (d m)
    exact this.symm
  have hisurj : Function.Surjective (CharacterModule.dual (R := A) i) :=
    CharacterModule.dual_surjective_of_injective i Subtype.val_injective
  obtain ⟨w, hw⟩ := factor_surj (CharacterModule.dual (R := A) i) hisurj
    (LinearMap.id - CharacterModule.dual d ∘ₗ v) (by
      intro χ hχ
      obtain ⟨θ, rfl⟩ := char_exact d χ hχ
      exact hp θ)
  have hw' : ∀ χ : CharacterModule M, w (CharacterModule.dual i χ) =
      χ - CharacterModule.dual d (v χ) := hw
  have hdi : ∀ θ : CharacterModule N, CharacterModule.dual i (CharacterModule.dual d θ) = 0 := by
    intro θ
    ext x
    change θ (d (x : M)) = 0
    rw [LinearMap.mem_ker.mp x.2, map_zero]
  have hiw : ∀ ξ : CharacterModule (LinearMap.ker d), CharacterModule.dual i (w ξ) = ξ := by
    intro ξ
    obtain ⟨χ, rfl⟩ := hisurj ξ
    rw [hw', map_sub, hdi, sub_zero]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let ψ : CharacterModule (P ⊗[A] M) := CharacterModule.uncurry (w ∘ₗ CharacterModule.curry c)
    have hψ : ∀ z', ψ (i.lTensor P z') = c z' := by
      intro z'
      induction z' using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | tmul p x =>
        rw [LinearMap.lTensor_tmul]
        change CharacterModule.dual i (w (CharacterModule.curry c p)) x = c (p ⊗ₜ[A] x)
        rw [hiw]
        rfl
      | add z1 z2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    rw [← hψ, hz, map_zero]
  · intro y hy
    by_contra hcon
    have hne : (LinearMap.range (i.lTensor P)).mkQ y ≠ 0 := by
      intro h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hcon h0
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    let ψ : CharacterModule (P ⊗[A] M) := CharacterModule.dual (LinearMap.range (i.lTensor P)).mkQ c
    have hψ0 : ∀ z, ψ (i.lTensor P z) = 0 := by
      intro z
      change c ((LinearMap.range (i.lTensor P)).mkQ (i.lTensor P z)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ z), map_zero]
    have hψy : ψ y ≠ 0 := hc
    have h5 : ∀ p : P, CharacterModule.curry ψ p =
        CharacterModule.dual d (v (CharacterModule.curry ψ p)) := by
      intro p
      have h6 : CharacterModule.dual i (CharacterModule.curry ψ p) = 0 := by
        ext x
        change ψ (i.lTensor P (p ⊗ₜ[A] x)) = 0
        exact hψ0 _
      have h7 := hw' (CharacterModule.curry ψ p)
      rw [h6, map_zero] at h7
      exact (sub_eq_zero.mp h7.symm)
    let θ : CharacterModule (P ⊗[A] N) := CharacterModule.uncurry (v ∘ₗ CharacterModule.curry ψ)
    have h8 : ∀ z, ψ z = θ (d.lTensor P z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | tmul p m =>
        rw [LinearMap.lTensor_tmul]
        change CharacterModule.curry ψ p m = v (CharacterModule.curry ψ p) (d m)
        conv_lhs => rw [h5 p]
        rfl
      | add z1 z2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    apply hψy
    rw [h8, hy, map_zero]

end key
end OMA.W2668
namespace OMA.W2668
open CategoryTheory CategoryTheory.Limits TensorProduct

theorem effective_of_parts {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h1 : (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).ReflectsIsomorphisms)
    (h2 : ∀ {M N : ModuleCat.{u} A} (f g : M ⟶ N)
      [(ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).IsCosplitPair f g],
      PreservesLimit (parallelPair f g) (ModuleCat.extendScalars.{u,u,u} (algebraMap A B))) :
    OMA.S_mo_366399.Effective A B := by
  have : Comonad.HasEqualizerOfIsCosplitPair (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)) :=
    ⟨fun _ _ => inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)) :=
    ⟨fun f g => h2 f g⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A B))).eqv

end OMA.W2668
namespace OMA.W2668
open CategoryTheory CategoryTheory.Limits TensorProduct

section bridge
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The module structure used by `extendScalars`. -/
abbrev mB (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Module A B :=
  Module.compHom B (algebraMap A B)

abbrev TB (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (X : Type u) [AddCommGroup X]
    [Module A X] : Type u := @TensorProduct A _ B X _ _ (mB A B) _

theorem unit_apply (M : ModuleCat.{u} A) (x : M) :
    (((ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A B)).unit.app M).hom x : TB A B M) =
      @TensorProduct.tmul A _ B M _ _ (mB A B) _ (1 : B) x := rfl

theorem map_apply {M N : ModuleCat.{u} A} (f : M ⟶ N) (z : TB A B M) :
    ((((ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).map f).hom z : TB A B N)) =
      @LinearMap.lTensor A _ B M N _ _ _ (mB A B) _ _ f.hom z := rfl

end bridge
end OMA.W2668
namespace OMA.W2668
open CategoryTheory CategoryTheory.Limits TensorProduct

section cat
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem mB_eq : mB A B = Algebra.toModule := by
  apply Module.ext'
  intro r m
  exact (Algebra.smul_def r m).symm

theorem pure_gen (m : Module A B) (hm : m = Algebra.toModule) :
    (∀ (X : Type u) [AddCommGroup X] [Module A X],
      Function.Injective (fun x : X => @TensorProduct.tmul A _ B X _ _ m _ (1 : B) x)) ↔
    OMA.S_mo_366399.PureMap A B := by
  subst hm
  exact Iff.rfl

theorem pure_mB : (∀ (X : Type u) [AddCommGroup X] [Module A X],
      Function.Injective (fun x : X => @TensorProduct.tmul A _ B X _ _ (mB A B) _ (1 : B) x)) ↔
    OMA.S_mo_366399.PureMap A B := pure_gen _ mB_eq

theorem pure_of_effective (h : OMA.S_mo_366399.Effective A B) : OMA.S_mo_366399.PureMap A B := by
  rw [← pure_mB]
  intro X _ _
  haveI := h
  have hF : (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).Faithful :=
    Functor.Faithful.of_iso
      (Comonad.comparisonForget (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A B)))
  have hm : Mono ((ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A B)).unit.app
      (ModuleCat.of A X)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp hm

theorem reflects (hp : OMA.S_mo_366399.PureMap A B) :
    (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).ReflectsIsomorphisms := by
  rw [← pure_mB] at hp
  refine ⟨fun {M N} f hf => ?_⟩
  letI : Module A B := mB A B
  have hb : Function.Bijective (f.hom.lTensor B) :=
    ConcreteCategory.bijective_of_isIso
      ((ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).map f)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · change Function.Injective f.hom
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hp M
    change (1 : B) ⊗ₜ[A] x = (1 : B) ⊗ₜ[A] (0 : M)
    apply hb.1
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hx, map_zero]
  · intro n
    have hq0 : (LinearMap.range f.hom).mkQ ∘ₗ f.hom = 0 := LinearMap.range_mkQ_comp _
    obtain ⟨z, hz⟩ := hb.2 ((1 : B) ⊗ₜ[A] n)
    have h1 : (1 : B) ⊗ₜ[A] ((LinearMap.range f.hom).mkQ n) =
        (1 : B) ⊗ₜ[A] (0 : N ⧸ LinearMap.range f.hom) := by
      rw [← LinearMap.lTensor_tmul, ← hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hq0,
        LinearMap.lTensor_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    have h2 := hp (N ⧸ LinearMap.range f.hom) h1
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
    exact h2

theorem preserves (hp : OMA.S_mo_366399.PureMap A B) {M N : ModuleCat.{u} A} (f g : M ⟶ N)
    [hs : (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).IsCosplitPair f g] :
    PreservesLimit (parallelPair f g) (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)) := by
  rw [← pure_mB] at hp
  obtain ⟨σ₀, hσ₀⟩ := @exists_sigma0 A _ B _ (mB A B) (1 : B) hp
  obtain ⟨W, h, ⟨s⟩⟩ := hs.splittable
  letI : Module A B := mB A B
  let t : B ⊗[A] N →ₗ[A] B ⊗[A] M :=
    ((ModuleCat.restrictScalars (algebraMap A B)).map s.rightRetraction).hom
  let d : M →ₗ[A] N := g.hom - f.hom
  have e1 : ∀ y : B ⊗[A] M, t (g.hom.lTensor B y) = y := fun y =>
    ConcreteCategory.congr_hom s.bottom_rightRetraction y
  have e3 : ∀ w, f.hom.lTensor B (h.hom w) = g.hom.lTensor B (h.hom w) := fun w =>
    ConcreteCategory.congr_hom s.condition w
  have hd : ∀ y : B ⊗[A] M, d.lTensor B y = g.hom.lTensor B y - f.hom.lTensor B y := by
    intro y
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply]
  have e3' : ∀ w : W, d.lTensor B (h.hom w) = 0 := fun w =>
    (hd _).trans (sub_eq_zero.mpr (e3 w).symm)
  have e2 : ∀ y : B ⊗[A] M, ∃ w : B ⊗[A] M, t (f.hom.lTensor B y) = w ∧ d.lTensor B w = 0 :=
    fun y => ⟨h.hom (s.leftRetraction.hom y),
      ConcreteCategory.congr_hom s.top_rightRetraction y, e3' _⟩
  have ht : ∀ y, d.lTensor B (t (d.lTensor B y)) = d.lTensor B y := by
    intro y
    obtain ⟨w, hw, hw0⟩ := e2 y
    have h9 : t (d.lTensor B y) = y - w := by rw [hd y, map_sub, e1, hw]
    rw [h9, map_sub, hw0, sub_zero]
  obtain ⟨k1, k2⟩ := key hσ₀ d t ht
  have hw : ModuleCat.ofHom (LinearMap.ker d).subtype ≫ f =
      ModuleCat.ofHom (LinearMap.ker d).subtype ≫ g := by
    ext x
    have := LinearMap.mem_ker.mp x.2
    change f.hom x = g.hom x
    rw [LinearMap.sub_apply, sub_eq_zero] at this
    exact this.symm
  have hlim : IsLimit (Fork.ofι (ModuleCat.ofHom (LinearMap.ker d).subtype) hw) := by
    refine Fork.IsLimit.mk _ (fun c => ModuleCat.ofHom
      (LinearMap.codRestrict (LinearMap.ker d) c.ι.hom (fun x => ?_))) ?_ ?_
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact (ConcreteCategory.congr_hom c.condition x).symm
    · intro c
      ext x
      rfl
    · intro c m hm
      ext x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom hm x
  refine preservesLimit_of_preserves_limit_cone hlim ?_
  refine (isLimitMapConeForkEquiv _ hw).symm ?_
  let Fι := (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).map
      (ModuleCat.ofHom (LinearMap.ker d).subtype)
  have hinj : Function.Injective Fι.hom := k1
  have hmem : ∀ (c : Fork ((ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).map f)
      ((ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).map g)) (x : c.pt),
      c.ι.hom x ∈ LinearMap.range Fι.hom := by
    intro c x
    apply k2
    exact (hd _).trans (sub_eq_zero.mpr (ConcreteCategory.congr_hom c.condition x).symm)
  refine Fork.IsLimit.mk _ (fun c => ModuleCat.ofHom (X := c.pt)
      (Y := (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).obj
        (ModuleCat.of A (LinearMap.ker d)))
      ((LinearEquiv.ofInjective Fι.hom hinj).symm.toLinearMap ∘ₗ
        LinearMap.codRestrict _ c.ι.hom (hmem c))) ?_ ?_
  · intro c
    ext x
    have := congrArg Subtype.val ((LinearEquiv.ofInjective Fι.hom hinj).apply_symm_apply
      ⟨c.ι.hom x, hmem c x⟩)
    exact this
  · intro c m hm
    ext x
    apply hinj
    have h1 := congrArg Subtype.val ((LinearEquiv.ofInjective Fι.hom hinj).apply_symm_apply
      ⟨c.ι.hom x, hmem c x⟩)
    have h2 := ConcreteCategory.congr_hom hm x
    exact h2.trans h1.symm
end cat
end OMA.W2668
namespace OMA.W2668
open CategoryTheory CategoryTheory.Limits TensorProduct

theorem effective_iff_pure {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] :
    OMA.S_mo_366399.Effective A B ↔ OMA.S_mo_366399.PureMap A B :=
  ⟨pure_of_effective, fun hp => effective_of_parts (reflects hp) (fun f g => preserves hp f g)⟩

theorem part2 : ∃ (f g : ℤ × ℤ →+* ZMod 2),
      IsRegularMono (CommRingCat.ofHom (algebraMap (f.eqLocus g) (ℤ × ℤ))) ∧
      ¬ OMA.S_mo_366399.Effective (f.eqLocus g) (ℤ × ℤ) := by
  refine ⟨(Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ),
    (Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ), ?_, ?_⟩
  · exact ⟨⟨{ Z := CommRingCat.of (ZMod 2)
              left := CommRingCat.ofHom ((Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ))
              right := CommRingCat.ofHom ((Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ))
              w := (CommRingCat.equalizerFork _ _).condition
              isLimit := CommRingCat.equalizerForkIsLimit _ _ }⟩⟩
  · intro h
    have hp := effective_iff_pure.mp h
    set S := ((Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ)).eqLocus
      ((Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ)) with hS
    let x0 : S := ⟨((2 : ℤ), (0 : ℤ)), by
      change ((2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2)
      decide⟩
    let q : S ⧸ Ideal.span {(2 : S)} := Ideal.Quotient.mk _ 1
    have hq2 : (2 : S) • q = 0 := by
      change Ideal.Quotient.mk _ ((2 : S) * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have hx0 : x0 • (1 : ℤ × ℤ) = (2 : S) • (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) := by
      change ((2 : ℤ), (0 : ℤ)) * (1 : ℤ × ℤ) = ((2 : ℤ × ℤ)) * ((1 : ℤ), (0 : ℤ))
      ext <;> simp
    have h1 : (1 : ℤ × ℤ) ⊗ₜ[S] (x0 • q) = (1 : ℤ × ℤ) ⊗ₜ[S] (0 : S ⧸ Ideal.span {(2 : S)}) := by
      rw [← TensorProduct.smul_tmul, hx0, TensorProduct.smul_tmul, hq2, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    have h2 := hp (S ⧸ Ideal.span {(2 : S)}) h1
    have h3 : Ideal.Quotient.mk (Ideal.span {(2 : S)}) (x0 * 1) = 0 := h2
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h3
    obtain ⟨⟨⟨a, b⟩, hab⟩, hEq⟩ := h3
    have e1 : (2 : ℤ) = 2 * a := congrArg (fun p : S => p.1.1) hEq
    have e2 : (0 : ℤ) = 2 * b := congrArg (fun p : S => p.1.2) hEq
    have ha : a = 1 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    have : ((1 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := hab
    revert this
    decide

theorem part3 : OMA.S_mo_366399.Effective ℤ (ℤ × ZMod 2) := by
  rw [effective_iff_pure]
  intro X _ _
  let fstL : ℤ × ZMod 2 →ₗ[ℤ] ℤ :=
    { toFun := Prod.fst, map_add' := fun _ _ => rfl, map_smul' := by intro a x; simp }
  apply Function.LeftInverse.injective (g := fun z => TensorProduct.lid ℤ X (fstL.rTensor X z))
  intro x
  change TensorProduct.lid ℤ X (fstL.rTensor X ((1 : ℤ × ZMod 2) ⊗ₜ[ℤ] x)) = x
  rw [LinearMap.rTensor_tmul]
  change TensorProduct.lid ℤ X ((1 : ℤ) ⊗ₜ[ℤ] x) = x
  rw [TensorProduct.lid_tmul]
  exact @one_smul ℤ X _ (@Module.toDistribMulAction ℤ X _ _ ‹Module ℤ X›).toMulAction x

theorem part5 : ∃ f : ℤ →ₗ[ℤ] ℤ, Function.Injective f ∧
      ¬ Function.Injective (f.lTensor (ℤ × ZMod 2)) := by
  refine ⟨(2 : ℤ) • LinearMap.id, ?_, ?_⟩
  · intro x y hxy
    have : (2 : ℤ) * x = 2 * y := hxy
    omega
  · intro hinj
    have h0 : ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor (ℤ × ZMod 2)
        (((0 : ℤ), (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ)) =
        ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor (ℤ × ZMod 2) 0 := by
      rw [LinearMap.lTensor_tmul, map_zero]
      change ((0 : ℤ), (1 : ZMod 2)) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) = 0
      rw [← TensorProduct.smul_tmul]
      have : (2 : ℤ) • (((0 : ℤ), (1 : ZMod 2)) : ℤ × ZMod 2) = 0 := by
        ext
        · simp
        · simp
          decide
      rw [this, TensorProduct.zero_tmul]
    have h1 := congrArg (TensorProduct.rid ℤ (ℤ × ZMod 2)) (hinj h0)
    rw [TensorProduct.rid_tmul, map_zero, one_smul] at h1
    have h2 : (1 : ZMod 2) = 0 := congrArg Prod.snd h1
    revert h2
    decide

theorem aux : type_of% @OMA.S_mo_366399.main.{u} := by
  refine ⟨fun A B _ _ _ => ⟨effective_iff_pure, fun hff => ⟨?_, ?_⟩⟩, part2, part3, ?_, part5⟩
  · rw [effective_iff_pure]
    intro X _ _
    exact Module.FaithfullyFlat.tensorProduct_mk_injective X
  · intro X Y Z _ _ _ _ _ _ f g
    exact Module.FaithfullyFlat.lTensor_exact_iff_exact A B f g
  · intro hflat
    obtain ⟨f, hf, hnf⟩ := part5
    exact hnf (Module.Flat.lTensor_preserves_injective_linearMap f hf)

end OMA.W2668

theorem OMA.solution : type_of% @OMA.S_mo_366399.main := OMA.W2668.aux
