import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

-- Step proof built on the merged parent proof proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.lean
-- by @ANaka (merged PR #147318): its body is reused unchanged below (final theorem renamed
-- OMA.reusedParent). New part: res_cor_H1_global at the end, the first half of the parent's
-- res_cor_tateShafarevich (same steps, stopped at the global H^1 pair).

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1
-- Credit: @ANaka
-- H2 := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],     (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →     ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],       ∃ (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)         (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),         ∀ x, cor (res x) = Module.finrank ℚ K • x

namespace OMA.B8Proof

section Part1_Cohomology
open CategoryTheory Limits ContinuousCohomology TopRep ContRepresentation

universe w u

variable {k : Type w} [Ring k] [TopologicalSpace k]
  {G H D : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

-- 1. Surjectivity and kernel of π X 1, and injectivity of iCycles 1
lemma iCycles_one_injective (X : TopRep k G) :
    Function.Injective ((homogeneousCochains X).iCycles 1).hom := by
  let K := homogeneousCochains X
  let hk := TopModuleCat.isLimitKer (K.d 1 2)
  let hc := HomologicalComplex.cyclesIsKernel K 1 2 (by simp)
  let e := IsLimit.conePointUniqueUpToIso hc hk
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp hc hk WalkingParallelPair.zero
  intro a b hab
  have h1 : (TopModuleCat.kerι (K.d 1 2)).hom (e.hom.hom a) =
      (TopModuleCat.kerι (K.d 1 2)).hom (e.hom.hom b) := by
    have ha := ConcreteCategory.congr_hom he a
    have hb := ConcreteCategory.congr_hom he b
    exact ha.trans (hab.trans hb.symm)
  exact (ConcreteCategory.bijective_of_isIso e.hom).1 (Subtype.val_injective h1)

lemma pi_one_surj (X : TopRep k G) : Function.Surjective (π X 1).hom := by
  let K := homogeneousCochains X
  let f := K.toCycles 0 1
  let hc := TopModuleCat.isColimitCoker f
  let hπ := K.homologyIsCokernel 0 1 (by simp)
  let e := IsColimit.coconePointUniqueUpToIso hc hπ
  have he : CategoryStruct.comp (TopModuleCat.cokerπ f) e.hom = K.homologyπ 1 :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hπ WalkingParallelPair.one
  intro y
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 y
  obtain ⟨z, rfl⟩ := TopModuleCat.cokerπ_surjective f t
  exact ⟨z, (ConcreteCategory.congr_hom he z).symm⟩

lemma pi_one_eq_zero_iff (X : TopRep k G) (z : cocycles X 1) :
    (π X 1).hom z = 0 ↔
      ∃ u : (homogeneousCochains X).X 0,
        ((homogeneousCochains X).d 0 1).hom u = ((homogeneousCochains X).iCycles 1).hom z := by
  let K := homogeneousCochains X
  let f := K.toCycles 0 1
  let hc := TopModuleCat.isColimitCoker f
  let hπ := K.homologyIsCokernel 0 1 (by simp)
  let e := IsColimit.coconePointUniqueUpToIso hc hπ
  have he : CategoryStruct.comp (TopModuleCat.cokerπ f) e.hom = K.homologyπ 1 :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hπ WalkingParallelPair.one
  have h1 : (π X 1).hom z = 0 ↔ (TopModuleCat.cokerπ f).hom z = 0 := by
    rw [show (π X 1).hom z = e.hom ((TopModuleCat.cokerπ f).hom z) from
      (ConcreteCategory.congr_hom he z).symm]
    constructor
    · intro hz
      apply (ConcreteCategory.bijective_of_isIso e.hom).1
      rw [hz, map_zero]
    · intro hz
      rw [hz, map_zero]
  rw [h1, TopModuleCat.hom_cokerπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have hcomp := K.toCycles_i 0 1
    have h2 : (K.iCycles 1).hom (f.hom u) = (K.d 0 1).hom u :=
      ConcreteCategory.congr_hom hcomp u
    exact h2.symm.trans (congrArg (K.iCycles 1).hom hu)
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply iCycles_one_injective X
    have hcomp := K.toCycles_i 0 1
    have h2 : (K.iCycles 1).hom (f.hom u) = (K.d 0 1).hom u :=
      ConcreteCategory.congr_hom hcomp u
    exact h2.trans hu

-- 2. Explicit formulas for d 0 1 and cocycle condition in degree 1
lemma d_zero_one_apply (X : TopRep k G) (u : (homogeneousCochains X).X 0) (a b : G) :
    (((homogeneousCochains X).d 0 1).hom u).1 a b = u.1 b - u.1 a := by
  rw [homogeneousCochains.d_apply]
  change ((d X 1).hom u.1) a b = u.1 b - u.1 a
  simp [d_succ, d_zero, ContIntertwiningMap.sub_apply, hom_sub]

lemma cocycle_one_eq (X : TopRep k G) (z : cocycles X 1) (a b c : G) :
    (((homogeneousCochains X).iCycles 1).hom z).1 b c -
      (((homogeneousCochains X).iCycles 1).hom z).1 a c +
      (((homogeneousCochains X).iCycles 1).hom z).1 a b = 0 := by
  have hcomp := (homogeneousCochains X).iCycles_d 1 2
  have hz := ConcreteCategory.congr_hom hcomp z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at hz
  have hval := congrArg (fun v : (homogeneousCochains X).X 2 ↦ v.1 a b c) hz
  rw [homogeneousCochains.d_apply] at hval
  change ((d X 2).hom (((homogeneousCochains X).iCycles 1).hom z).1) a b c = 0 at hval
  have hexp : ((d X 2).hom (((homogeneousCochains X).iCycles 1).hom z).1) a b c =
      (((homogeneousCochains X).iCycles 1).hom z).1 b c -
        ((((homogeneousCochains X).iCycles 1).hom z).1 a c -
          (((homogeneousCochains X).iCycles 1).hom z).1 a b) := by
    simp only [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply, hom_ofHom]
    rfl
  rw [hexp, sub_sub_eq_add_sub] at hval
  rw [← hval]
  abel

lemma cocycle_one_add (X : TopRep k G) (z : cocycles X 1) (a b c : G) :
    (((homogeneousCochains X).iCycles 1).hom z).1 a b +
      (((homogeneousCochains X).iCycles 1).hom z).1 b c =
      (((homogeneousCochains X).iCycles 1).hom z).1 a c := by
  have h := cocycle_one_eq X z a b c
  rw [← sub_eq_zero, ← h]
  abel

lemma cocycle_one_sub_eq (X : TopRep k G) (z : cocycles X 1) (a b c d : G) :
    (((homogeneousCochains X).iCycles 1).hom z).1 a b -
      (((homogeneousCochains X).iCycles 1).hom z).1 c d =
      (((homogeneousCochains X).iCycles 1).hom z).1 d b -
      (((homogeneousCochains X).iCycles 1).hom z).1 c a := by
  have h1 := cocycle_one_add X z c a b
  have h2 := cocycle_one_add X z c d b
  have h4 : ((((homogeneousCochains X).iCycles 1).hom z).1 c a +
      (((homogeneousCochains X).iCycles 1).hom z).1 a b) -
      ((((homogeneousCochains X).iCycles 1).hom z).1 c d +
      (((homogeneousCochains X).iCycles 1).hom z).1 d b) = 0 := sub_eq_zero.mpr (h1.trans h2.symm)
  rw [← sub_eq_zero, ← h4]
  abel

lemma invariant_one_apply (X : TopRep k G) (f : (homogeneousCochains X).X 1) (g a b : G) :
    X.ρ g (f.1 (g⁻¹ * a) (g⁻¹ * b)) = f.1 a b :=
  congrArg (fun v : C(G, C(G, X)) ↦ v a b) (f.2 g)

lemma invariant_one_mul (X : TopRep k G) (f : (homogeneousCochains X).X 1) (g a b : G) :
    X.ρ g (f.1 a b) = f.1 (g * a) (g * b) := by
  have h := invariant_one_apply X f g (g * a) (g * b)
  simpa [inv_mul_cancel_left] using h

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma rep_mul_apply (X : TopRep k G) (g₁ g₂ : G) (m : X) :
    X.ρ (g₁ * g₂) m = X.ρ g₁ (X.ρ g₂ m) := by
  rw [map_mul]
  rfl

-- 3. Conjugation homomorphism and invariance of kernels on H¹(G, X)

lemma add_comm_four {A : Type*} [AddCommGroup A] {a b c d e f : A}
    (h1 : a - b = c) (h2 : c - d = e - f) : (a - e) - (b - f) = d := by
  rw [← sub_eq_zero]
  have h : (a - e) - (b - f) - d = ((a - b) - d) - (e - f) := by abel
  rw [h, h1, h2, sub_self]

lemma cochain_one_eval_continuous [LocallyCompactSpace G] (X : TopRep k G)
    (f : (homogeneousCochains X).X 1) {T : Type*} [TopologicalSpace T] {a b : T → G}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t ↦ f.1 (a t) (b t)) :=
  continuous_eval.comp ((f.1.continuous.comp ha).prodMk hb)

lemma congr_topModule_comp {M N P Q : TopModuleCat k}
    {f₁ : M ⟶ N} {g₁ : N ⟶ Q} {f₂ : M ⟶ P} {g₂ : P ⟶ Q}
    (h : CategoryStruct.comp f₁ g₁ = CategoryStruct.comp f₂ g₂) (x : M) :
    g₁.hom (f₁.hom x) = g₂.hom (f₂.hom x) :=
  ConcreteCategory.congr_hom h x

lemma cochainsMap_one_apply {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (α : A →ₜ* B) (X : TopRep k B) (f : (homogeneousCochains X).X 1) (a b : A) :
    (((cochainsMap α (𝟙 (res (α : A →* B) X))).f 1).hom f).1 a b = f.1 (α a) (α b) := rfl

lemma iCycles_cocyclesMap {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (α : A →ₜ* B) (X : TopRep k B) (z : cocycles X 1) :
    ((homogeneousCochains (res (α : A →* B) X)).iCycles 1).hom ((cocyclesMap α (𝟙 _) 1).hom z) =
      ((cochainsMap α (𝟙 _)).f 1).hom (((homogeneousCochains X).iCycles 1).hom z) :=
  congr_topModule_comp (HomologicalComplex.cyclesMap_i (cochainsMap α (𝟙 _)) 1) z

lemma ker_map_imp_of_conj [LocallyCompactSpace G] [LocallyCompactSpace D] (X : TopRep k G) {α β : D →ₜ* G} (γ : G)
    (h : ∀ d, α d = γ⁻¹ * β d * γ) (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map α (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map β (𝟙 _) 1).hom x = 0 := by
  obtain ⟨z, rfl⟩ := pi_one_surj X x
  have hπ_α : (ContinuousCohomology.map α (𝟙 _) 1).hom ((π X 1).hom z) =
      (π (res (α : D →* G) X) 1).hom ((cocyclesMap α (𝟙 _) 1).hom z) :=
    congr_topModule_comp (ContinuousCohomology.π_map α (𝟙 _) 1) z
  have hπ_β : (ContinuousCohomology.map β (𝟙 _) 1).hom ((π X 1).hom z) =
      (π (res (β : D →* G) X) 1).hom ((cocyclesMap β (𝟙 _) 1).hom z) :=
    congr_topModule_comp (ContinuousCohomology.π_map β (𝟙 _) 1) z
  rw [hπ_α, pi_one_eq_zero_iff] at hx
  rw [hπ_β, pi_one_eq_zero_iff]
  obtain ⟨u, hu⟩ := hx
  let f := ((homogeneousCochains X).iCycles 1).hom z
  have hi_α := iCycles_cocyclesMap α X z
  have hi_β := iCycles_cocyclesMap β X z
  let v_fun : C(D, X) :=
    ⟨fun d ↦ X.ρ γ (u.1 d) - f.1 (β d) (β d * γ),
      ((X.ρ γ).continuous.comp u.1.continuous).sub
        (cochain_one_eval_continuous X f β.continuous (β.continuous.mul continuous_const))⟩
  have hv_inv : v_fun ∈ (resolution'X (res (β : D →* G) X) 0).ρ.invariants := by
    intro g
    ext d
    change X.ρ (β g) (X.ρ γ (u.1 (g⁻¹ * d)) - f.1 (β (g⁻¹ * d)) (β (g⁻¹ * d) * γ)) =
      X.ρ γ (u.1 d) - f.1 (β d) (β d * γ)
    rw [map_sub, ← rep_mul_apply]
    have hbg : β g * γ = γ * α g := by rw [h g]; group
    rw [hbg, rep_mul_apply]
    have hu_inv : X.ρ (α g) (u.1 (g⁻¹ * d)) = u.1 d :=
      congrArg (fun w : C(D, X) ↦ w d) (u.2 g)
    rw [hu_inv, invariant_one_mul]
    congr 1
    have h1 : β g * β (g⁻¹ * d) = β d := by rw [← map_mul, mul_inv_cancel_left]
    have h2 : β g * (β (g⁻¹ * d) * γ) = β d * γ := by rw [← mul_assoc, h1]
    rw [h1, h2]
  let v : (homogeneousCochains (res (β : D →* G) X)).X 0 := ⟨v_fun, hv_inv⟩
  refine ⟨v, ?_⟩
  rw [hi_β]
  apply Subtype.ext
  ext a b
  rw [d_zero_one_apply, cochainsMap_one_apply]
  have hu_ab : u.1 b - u.1 a = f.1 (α a) (α b) := by
    have h0 := congrArg (fun w : (homogeneousCochains (res (α : D →* G) X)).X 1 ↦ w.1 a b)
      (hu.trans hi_α)
    rw [d_zero_one_apply, cochainsMap_one_apply] at h0
    exact h0
  change (X.ρ γ (u.1 b) - f.1 (β b) (β b * γ)) - (X.ρ γ (u.1 a) - f.1 (β a) (β a * γ)) =
    f.1 (β a) (β b)
  have h1 : X.ρ γ (u.1 b) - X.ρ γ (u.1 a) = f.1 (β a * γ) (β b * γ) := by
    rw [← map_sub, hu_ab, invariant_one_mul, h a, h b]
    congr 1 <;> group
  have h2 : f.1 (β a * γ) (β b * γ) - f.1 (β a) (β b) =
      f.1 (β b) (β b * γ) - f.1 (β a) (β a * γ) :=
    cocycle_one_sub_eq X z (β a * γ) (β b * γ) (β a) (β b)
  exact add_comm_four h1 h2

lemma ker_map_eq_of_conj [LocallyCompactSpace G] [LocallyCompactSpace D] (X : TopRep k G) {α β : D →ₜ* G} (γ : G)
    (h : ∀ d, α d = γ⁻¹ * β d * γ) (x : continuousCohomology 1 X) :
    (ContinuousCohomology.map α (𝟙 _) 1).hom x = 0 ↔
      (ContinuousCohomology.map β (𝟙 _) 1).hom x = 0 :=
  ⟨ker_map_imp_of_conj X γ h x,
    ker_map_imp_of_conj X γ⁻¹ (fun d ↦ by rw [inv_inv, h d]; group) x⟩

-- 4. Corestriction cochain map for a finite-index open subgroup image φ : H →ₜ* G
def coind₁Pullback (φ : H →ₜ* G) (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g)
    {V W : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul k V] [AddCommGroup W] [Module k W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul k W] {π : ContRepresentation k G V} {π' : ContRepresentation k H W}
    (f : π' →ⁱL π.restrict (φ : H →* G)) :
    π'.coind₁ →ⁱL π.coind₁.restrict (φ : H →* G) where
  toContinuousLinearMap := (ContinuousMap.compCLM k V ρ).comp (coind₁Map f).toContinuousLinearMap
  isIntertwining' h := by
    ext F g
    change f (π' h (F (h⁻¹ * ρ g))) = π (φ h) (f (F (ρ ((φ h)⁻¹ * g))))
    rw [← map_inv, hρ h⁻¹ g, f.isIntertwining h, ContRepresentation.restrict_apply_apply]
    rfl

def pullbackMap (φ : H →ₜ* G) (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g) (X : TopRep k G) :
    (i : ℕ) → resolutionX (res (φ : H →* G) X) i ⟶ res (φ : H →* G) (resolutionX X i)
  | 0 => 𝟙 (res (φ : H →* G) X)
  | i + 1 =>
    ConcreteCategory.ofHom (C := TopRep k H)
      (X := resolutionX (res (φ : H →* G) X) (i + 1))
      (Y := res (φ : H →* G) (resolutionX X (i + 1)))
      (coind₁Pullback φ ρ hρ (pullbackMap φ ρ hρ X i).hom)

lemma pullbackMap_comp_d (φ : H →ₜ* G) (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g)
    (X : TopRep k G) (i : ℕ) :
    CategoryStruct.comp (pullbackMap φ ρ hρ X i) ((resFunctor (φ : H →* G)).map (d X i)) =
      CategoryStruct.comp (d (res (φ : H →* G) X) i) (pullbackMap φ ρ hρ X (i + 1)) := by
  induction i with
  | zero =>
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousMap.ext
    intro g
    rfl
  | succ i ih =>
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro F
    apply ContinuousMap.ext
    intro g
    have hih : (d X i).hom ((pullbackMap φ ρ hρ X i).hom (F (ρ g))) =
        (pullbackMap φ ρ hρ X (i + 1)).hom ((d (res (φ : H →* G) X) i).hom (F (ρ g))) :=
      congrArg (fun m ↦ m.hom (F (ρ g))) ih
    change ((d X (i + 1)).hom ((pullbackMap φ ρ hρ X (i + 1)).hom F)) g =
      (pullbackMap φ ρ hρ X (i + 1)).hom ((d (res (φ : H →* G) X) (i + 1)).hom F (ρ g))
    simp only [d_succ, hom_sub, ContIntertwiningMap.sub_apply, hom_ofHom,
      ContRepresentation.coind₁ι_toFun, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    rw [map_sub]
    change (pullbackMap φ ρ hρ X (i + 1)).hom F -
        (d X i).hom ((pullbackMap φ ρ hρ X i).hom (F (ρ g))) =
      (pullbackMap φ ρ hρ X (i + 1)).hom F -
        (pullbackMap φ ρ hρ X (i + 1)).hom ((d (res (φ : H →* G) X) i).hom (F (ρ g)))
    exact congrArg ((pullbackMap φ ρ hρ X (i + 1)).hom F - ·) hih

noncomputable def avgInvariants (φ : H →ₜ* G) [Fintype (G ⧸ φ.range)]
    (s : G ⧸ φ.range → G) (hs : ∀ x, QuotientGroup.mk (s x) = x)
    (Y : TopRep k G) :
    TopModuleCat.of k (res (φ : H →* G) Y).ρ.invariants ⟶ TopModuleCat.of k Y.ρ.invariants :=
  TopModuleCat.ofHom
    { toFun := fun v ↦
        ⟨∑ x : G ⧸ φ.range, Y.ρ (s x) v.1, by
          intro g
          simp only [map_sum]
          refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun x ↦ ?_
          have hmem : (s (g • x))⁻¹ * (g * s x) ∈ φ.range := by
            rw [← QuotientGroup.eq, hs]
            conv_lhs => rw [← hs x]
            rfl
          obtain ⟨h, hh⟩ := hmem
          change φ h = (s (g • x))⁻¹ * (g * s x) at hh
          have hmul : g * s x = s (g • x) * φ h := by
            rw [hh]; group
          change Y.ρ g (Y.ρ (s x) v.1) = Y.ρ (s (g • x)) v.1
          rw [← rep_mul_apply, hmul, rep_mul_apply]
          have hv : Y.ρ (φ h) v.1 = v.1 := v.2 h
          rw [hv]⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        simp [Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        apply Subtype.ext
        simp [Finset.smul_sum]
      cont := by
        refine continuous_induced_rng.2 ?_
        exact continuous_finsetSum _ fun x _ ↦ (Y.ρ (s x)).continuous.comp continuous_subtype_val }

noncomputable def corCochains (φ : H →ₜ* G) [Fintype (G ⧸ φ.range)]
    (s : G ⧸ φ.range → G) (hs : ∀ x, QuotientGroup.mk (s x) = x)
    (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g) (X : TopRep k G) :
    homogeneousCochains (res (φ : H →* G) X) ⟶ homogeneousCochains X where
  f i := CategoryStruct.comp
    (TopModuleCat.ofHom (pullbackMap φ ρ hρ X (i + 1)).hom.mapInvariants)
    (avgInvariants φ s hs (resolution'X X i))
  comm' i j hij := by
    subst hij
    ext v
    apply Subtype.ext
    rw [homogeneousCochains.d_eq, homogeneousCochains.d_eq]
    change (d X (i + 1)).hom (∑ x : G ⧸ φ.range, (resolution'X X i).ρ (s x)
        ((pullbackMap φ ρ hρ X (i + 1)).hom v.1)) =
      ∑ x : G ⧸ φ.range, (resolution'X X (i + 1)).ρ (s x)
        ((pullbackMap φ ρ hρ X (i + 2)).hom ((d (res (φ : H →* G) X) (i + 1)).hom v.1))
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine ((d X (i + 1)).hom.isIntertwining (s x) _).trans ?_
    congr 1
    exact congrArg (fun m ↦ m.hom v.1) (pullbackMap_comp_d φ ρ hρ X (i + 1))

lemma corCochains_one_apply (φ : H →ₜ* G) [Fintype (G ⧸ φ.range)]
    (s : G ⧸ φ.range → G) (hs : ∀ x, QuotientGroup.mk (s x) = x)
    (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g) (X : TopRep k G)
    (f : (homogeneousCochains (res (φ : H →* G) X)).X 1) (a b : G) :
    (((corCochains φ s hs ρ hρ X).f 1).hom f).1 a b =
      ∑ q : G ⧸ φ.range, X.ρ (s q) (f.1 (ρ ((s q)⁻¹ * a)) (ρ ((s q)⁻¹ * b))) := by
  change (∑ q : G ⧸ φ.range,
      ((resolution'X X 1).ρ (s q) ((pullbackMap φ ρ hρ X 2).hom f.1))) a b = _
  rw [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rfl

noncomputable def corMap (φ : H →ₜ* G) [Fintype (G ⧸ φ.range)]
    (s : G ⧸ φ.range → G) (hs : ∀ x, QuotientGroup.mk (s x) = x)
    (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g) (X : TopRep k G) :
    continuousCohomology 1 (res (φ : H →* G) X) ⟶ continuousCohomology 1 X :=
  HomologicalComplex.homologyMap (corCochains φ s hs ρ hρ X) 1

lemma corMap_comp_res [LocallyCompactSpace G] (φ : H →ₜ* G) [Fintype (G ⧸ φ.range)]
    (s : G ⧸ φ.range → G) (hs : ∀ x, QuotientGroup.mk (s x) = x)
    (ρ : C(G, H)) (hρ : ∀ h g, ρ (φ h * g) = h * ρ g)
    (X : TopRep k G) (x : continuousCohomology 1 X) :
    (corMap φ s hs ρ hρ X).hom ((ContinuousCohomology.map φ (𝟙 _) 1).hom x) =
      (Fintype.card (G ⧸ φ.range)) • x := by
  obtain ⟨z, rfl⟩ := pi_one_surj X x
  have h1 : (ContinuousCohomology.map φ (𝟙 _) 1).hom ((π X 1).hom z) =
      (π (res (φ : H →* G) X) 1).hom ((cocyclesMap φ (𝟙 _) 1).hom z) :=
    congr_topModule_comp (ContinuousCohomology.π_map φ (𝟙 _) 1) z
  have h2 : (corMap φ s hs ρ hρ X).hom
      ((π (res (φ : H →* G) X) 1).hom ((cocyclesMap φ (𝟙 _) 1).hom z)) =
      (π X 1).hom ((HomologicalComplex.cyclesMap (corCochains φ s hs ρ hρ X) 1).hom
        ((cocyclesMap φ (𝟙 _) 1).hom z)) :=
    congr_topModule_comp
      (HomologicalComplex.homologyπ_naturality (corCochains φ s hs ρ hρ X) 1)
      ((cocyclesMap φ (𝟙 _) 1).hom z)
  rw [h1, h2, ← map_nsmul, ← sub_eq_zero, ← map_sub, pi_one_eq_zero_iff]
  let f := ((homogeneousCochains X).iCycles 1).hom z
  let u_fun : C(G, X) :=
    ⟨fun g ↦ ∑ q : G ⧸ φ.range, f.1 g (s q * φ (ρ ((s q)⁻¹ * g))),
      continuous_finsetSum _ fun q _ ↦
        cochain_one_eval_continuous X f continuous_id
          (continuous_const.mul (φ.continuous.comp (ρ.continuous.comp (continuous_const.mul continuous_id))))⟩
  have hu_inv : u_fun ∈ (resolution'X X 0).ρ.invariants := by
    intro g
    ext a
    change X.ρ g (∑ q : G ⧸ φ.range, f.1 (g⁻¹ * a) (s q * φ (ρ ((s q)⁻¹ * (g⁻¹ * a))))) =
      ∑ q : G ⧸ φ.range, f.1 a (s q * φ (ρ ((s q)⁻¹ * a)))
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q ↦ ?_
    have hmem : (s (g • q))⁻¹ * (g * s q) ∈ φ.range := by
      rw [← QuotientGroup.eq, hs]
      conv_lhs => rw [← hs q]
      rfl
    obtain ⟨h, hh⟩ := hmem
    change φ h = (s (g • q))⁻¹ * (g * s q) at hh
    have hmul : g * s q = s (g • q) * φ h := by rw [hh]; group
    rw [invariant_one_mul, mul_inv_cancel_left]
    change f.1 a (g * (s q * φ (ρ ((s q)⁻¹ * (g⁻¹ * a))))) =
      f.1 a (s (g • q) * φ (ρ ((s (g • q))⁻¹ * a)))
    congr 1
    rw [← mul_assoc, hmul]
    have hinv : (s q)⁻¹ * (g⁻¹ * a) = φ h⁻¹ * ((s (g • q))⁻¹ * a) := by
      rw [map_inv, ← mul_assoc, ← mul_inv_rev, hmul]
      group
    rw [hinv, hρ h⁻¹ ((s (g • q))⁻¹ * a), map_mul, map_inv]
    group
  let u : (homogeneousCochains X).X 0 := ⟨u_fun, hu_inv⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  ext a b
  rw [d_zero_one_apply]
  have hi_cor : ((homogeneousCochains X).iCycles 1).hom
      ((HomologicalComplex.cyclesMap (corCochains φ s hs ρ hρ X) 1).hom
        ((cocyclesMap φ (𝟙 _) 1).hom z)) =
      ((corCochains φ s hs ρ hρ X).f 1).hom
        (((homogeneousCochains (res (φ : H →* G) X)).iCycles 1).hom
          ((cocyclesMap φ (𝟙 _) 1).hom z)) :=
    congr_topModule_comp
      (HomologicalComplex.cyclesMap_i (corCochains φ s hs ρ hρ X) 1)
      ((cocyclesMap φ (𝟙 _) 1).hom z)
  have hi_res := iCycles_cocyclesMap φ X z
  rw [map_sub, map_nsmul]
  change u_fun b - u_fun a =
    ((((homogeneousCochains X).iCycles 1).hom
      ((HomologicalComplex.cyclesMap (corCochains φ s hs ρ hρ X) 1).hom
        ((cocyclesMap φ (𝟙 _) 1).hom z))).1 a b - (Fintype.card (G ⧸ φ.range)) • f.1 a b)
  rw [hi_cor, hi_res, corCochains_one_apply]
  have hco_sum : (∑ q : G ⧸ φ.range,
      X.ρ (s q) ((((cochainsMap φ (𝟙 _)).f 1).hom f).1 (ρ ((s q)⁻¹ * a)) (ρ ((s q)⁻¹ * b)))) =
      ∑ q : G ⧸ φ.range, X.ρ (s q) (f.1 (φ (ρ ((s q)⁻¹ * a))) (φ (ρ ((s q)⁻¹ * b)))) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hco_sum]
  have hsum_eq : (∑ q : G ⧸ φ.range, X.ρ (s q) (f.1 (φ (ρ ((s q)⁻¹ * a))) (φ (ρ ((s q)⁻¹ * b))))) -
      (Fintype.card (G ⧸ φ.range)) • f.1 a b =
      ∑ q : G ⧸ φ.range, (f.1 (s q * φ (ρ ((s q)⁻¹ * a))) (s q * φ (ρ ((s q)⁻¹ * b))) - f.1 a b) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [invariant_one_mul]
  rw [hsum_eq]
  change (∑ q : G ⧸ φ.range, f.1 b (s q * φ (ρ ((s q)⁻¹ * b)))) -
      (∑ q : G ⧸ φ.range, f.1 a (s q * φ (ρ ((s q)⁻¹ * a)))) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (cocycle_one_sub_eq X z (s q * φ (ρ ((s q)⁻¹ * a))) (s q * φ (ρ ((s q)⁻¹ * b))) a b).symm

-- 5. Continuous left-equivariant retraction for open subgroup image
lemma exists_retraction_of_isOpen {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (ι : B →ₜ* A) (hopen : IsOpen (ι.range : Set A))
    (invFun : ι.range → B) (hinv_cont : Continuous invFun)
    (hinv_left : ∀ b, invFun ⟨ι b, ⟨b, rfl⟩⟩ = b)
    (hinv_mul : ∀ x y : ι.range, invFun (x * y) = invFun x * invFun y) :
    ∃ ρ : C(A, B), ∀ b a, ρ (ι b * a) = b * ρ a := by
  classical
  let R := QuotientGroup.rightRel ι.range
  let r : A → A := fun a ↦ Quotient.out (Quotient.mk R a)
  have hmem : ∀ a : A, a * (r a)⁻¹ ∈ ι.range := by
    intro a
    have hrel : R.r (r a) a := Quotient.exact (Quotient.out_eq (Quotient.mk R a))
    exact QuotientGroup.rightRel_apply.mp hrel
  have hr_eq : ∀ a₀ a : A, a * a₀⁻¹ ∈ ι.range → r a = r a₀ := by
    intro a₀ a ha
    have hq : Quotient.mk R a = Quotient.mk R a₀ :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
        have := ι.range.inv_mem ha
        simpa [mul_inv_rev] using this))
    dsimp [r]
    rw [hq]
  let ρfun : A → B := fun a ↦ invFun ⟨a * (r a)⁻¹, hmem a⟩
  have hcont : Continuous ρfun := by
    rw [continuous_iff_continuousAt]
    intro a₀
    let U : Set A := {a : A | a * a₀⁻¹ ∈ ι.range}
    have hU_open : IsOpen U := hopen.preimage (continuous_id.mul continuous_const)
    have ha₀_U : a₀ ∈ U := by change a₀ * a₀⁻¹ ∈ ι.range; rw [mul_inv_cancel]; exact ι.range.one_mem
    have hcontU : ContinuousOn ρfun U := by
      have hsub : Continuous (fun a : U ↦ invFun ⟨a.1 * (r a₀)⁻¹, by
          have h1 : a.1 * a₀⁻¹ ∈ ι.range := a.2
          have h2 : a₀ * (r a₀)⁻¹ ∈ ι.range := hmem a₀
          have hmul := ι.range.mul_mem h1 h2
          simpa [mul_assoc] using hmul⟩) :=
        hinv_cont.comp (continuous_induced_rng.2 (continuous_subtype_val.mul continuous_const))
      rw [continuousOn_iff_continuous_domRestrict]
      convert hsub using 1
      ext ⟨a, ha⟩
      dsimp [Set.domRestrict, ρfun]
      congr 1
      apply Subtype.ext
      simp [hr_eq a₀ a ha]
    exact hcontU.continuousAt (hU_open.mem_nhds ha₀_U)
  refine ⟨⟨ρfun, hcont⟩, fun b a ↦ ?_⟩
  have hba : (ι b * a) * a⁻¹ ∈ ι.range := by
    rw [mul_inv_cancel_right]; exact ⟨b, rfl⟩
  have hrba : r (ι b * a) = r a := hr_eq a (ι b * a) hba
  change invFun ⟨ι b * a * (r (ι b * a))⁻¹, _⟩ = b * invFun ⟨a * (r a)⁻¹, hmem a⟩
  have heq : (⟨ι b * a * (r (ι b * a))⁻¹, hmem (ι b * a)⟩ : ι.range) =
      ⟨ι b, ⟨b, rfl⟩⟩ * ⟨a * (r a)⁻¹, hmem a⟩ := by
    apply Subtype.ext
    change ι b * a * (r (ι b * a))⁻¹ = ι b * (a * (r a)⁻¹)
    rw [hrba, mul_assoc]
  rw [heq, hinv_mul, hinv_left]

-- 6. Mackey local triviality for corMap!

end Part1_Cohomology

section Part2_Galois
open CategoryTheory ContinuousCohomology TopRep

-- 0. Helpers for Field.absoluteGaloisGroup (which is a `def`, not an `abbrev`)
def galApply {F : Type*} [Field F] (σ : Field.absoluteGaloisGroup F) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ

lemma gal_ext {F : Type*} [Field F] {σ τ : Field.absoluteGaloisGroup F}
    (h : ∀ x, galApply σ x = galApply τ x) : σ = τ :=
  AlgEquiv.ext h

lemma galApply_mul {F : Type*} [Field F] (σ τ : Field.absoluteGaloisGroup F)
    (x : AlgebraicClosure F) : galApply (σ * τ) x = galApply σ (galApply τ x) := rfl

-- 1. Absolute Galois groups in characteristic 0 are compact, T2, hence locally compact
lemma compactSpace_absoluteGaloisGroup (F : Type*) [Field F] [CharZero F] :
    CompactSpace (Field.absoluteGaloisGroup F) := by
  have : IsGalois F (AlgebraicClosure F) := {}
  exact (inferInstance : CompactSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

lemma t2Space_absoluteGaloisGroup (F : Type*) [Field F] :
    T2Space (Field.absoluteGaloisGroup F) :=
  @krullTopology_t2 F (AlgebraicClosure F) _ _ _ _

lemma locallyCompactSpace_absoluteGaloisGroup (F : Type*) [Field F] [CharZero F] :
    LocallyCompactSpace (Field.absoluteGaloisGroup F) := by
  have := compactSpace_absoluteGaloisGroup F
  have := t2Space_absoluteGaloisGroup F
  infer_instance

-- 2. Any two F-embeddings AlgebraicClosure F →ₐ[F] M differ by an element of G_F
lemma algHom_mem_range_of_isAlgebraic {F M : Type*} [Field F] [Field M] [Algebra F M]
    (j₁ j₂ : AlgebraicClosure F →ₐ[F] M) (x : AlgebraicClosure F) :
    ∃ y : AlgebraicClosure F, j₁ x = j₂ y := by
  let p := minpoly F x
  have hmonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hsplits : (p.map (algebraMap F (AlgebraicClosure F))).Splits :=
    IsAlgClosed.splits _
  have hprod : p.map (algebraMap F (AlgebraicClosure F)) =
      ((p.map (algebraMap F (AlgebraicClosure F))).roots.map
        fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hsplits.eq_prod_roots_of_monic (hmonic.map _)
  have hcomp : j₂.toRingHom.comp (algebraMap F (AlgebraicClosure F)) = algebraMap F M :=
    j₂.comp_algebraMap
  have hmap : p.map (algebraMap F M) =
      ((p.map (algebraMap F (AlgebraicClosure F))).roots.map
        fun a ↦ Polynomial.X - Polynomial.C (j₂ a)).prod := by
    have h1 := congrArg (Polynomial.map j₂.toRingHom) hprod
    rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at h1
    refine h1.trans (congrArg Multiset.prod ?_)
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have heval : Polynomial.eval (j₁ x) (p.map (algebraMap F M)) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  rw [hmap, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at heval
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp heval
  refine ⟨a, ?_⟩
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at ha
  exact ha

lemma conj_of_two_algHoms {F M : Type*} [Field F] [Field M] [Algebra F M]
    (j₁ j₂ : AlgebraicClosure F →ₐ[F] M) :
    ∃ γ : Field.absoluteGaloisGroup F, ∀ x, j₁ x = j₂ (galApply γ x) := by
  have hex : ∀ x, ∃ y, j₁ x = j₂ y := algHom_mem_range_of_isAlgebraic j₁ j₂
  choose γ_fun hγ using hex
  have hinj : Function.Injective j₂ := j₂.injective
  let γHom : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    { toFun := γ_fun
      map_one' := hinj (by rw [← hγ, map_one, map_one])
      map_mul' := fun a b ↦ hinj (by rw [← hγ, map_mul, map_mul, hγ, hγ])
      map_zero' := hinj (by rw [← hγ, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [← hγ, map_add, map_add, hγ, hγ])
      commutes' := fun r ↦ hinj (by rw [← hγ, AlgHom.commutes, AlgHom.commutes]) }
  have hbij : Function.Bijective γHom := by
    refine ⟨γHom.injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := algHom_mem_range_of_isAlgebraic j₂ j₁ y
    exact ⟨x, hinj ((hγ x).symm.trans hx.symm)⟩
  exact ⟨AlgEquiv.ofBijective γHom hbij, fun x ↦ hγ x⟩

-- 3. Explicit algebraic closure lift inside Field.absoluteGaloisGroup.map
noncomputable def mapLift {F L : Type*} [Field F] [Field L] (f : F →+* L) :
    AlgebraicClosure F →+* AlgebraicClosure L :=
  letI : Algebra F L := f.toAlgebra
  (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := AlgebraicClosure L)).toRingHom

lemma mapLift_comp_algebraMap {F L : Type*} [Field F] [Field L] (f : F →+* L) :
    (mapLift f).comp (algebraMap F (AlgebraicClosure F)) =
      (algebraMap L (AlgebraicClosure L)).comp f := by
  let _ : Algebra F L := f.toAlgebra
  ext x
  exact (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F)
    (M := AlgebraicClosure L)).commutes x

lemma mapLift_comm {F L : Type*} [Field F] [Field L] (f : F →+* L)
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure F) :
    mapLift f (galApply (Field.absoluteGaloisGroup.map f σ) x) = galApply σ (mapLift f x) := by
  let _ : Algebra F L := f.toAlgebra
  let g : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure L) := g.toAlgebra
  exact ((galApply σ).restrictScalarsHom F).restrictNormal_commutes (AlgebraicClosure F) x

lemma map_comp_conj {F M L : Type*} [Field F] [Field M] [Field L]
    (f₁ : F →+* M) (f₂ : M →+* L) :
    ∃ γ : Field.absoluteGaloisGroup F, ∀ σ : Field.absoluteGaloisGroup L,
      ((Field.absoluteGaloisGroup.map f₁).comp (Field.absoluteGaloisGroup.map f₂)) σ =
        γ⁻¹ * Field.absoluteGaloisGroup.map (f₂.comp f₁) σ * γ := by
  let _ : Algebra F L := (f₂.comp f₁).toAlgebra
  let j₁ : AlgebraicClosure F →ₐ[F] AlgebraicClosure L :=
    { toRingHom := (mapLift f₂).comp (mapLift f₁)
      commutes' := fun r ↦ by
        change mapLift f₂ (mapLift f₁ (algebraMap F (AlgebraicClosure F) r)) =
          algebraMap L (AlgebraicClosure L) (f₂ (f₁ r))
        have h1 := RingHom.congr_fun (mapLift_comp_algebraMap f₁) r
        have h2 := RingHom.congr_fun (mapLift_comp_algebraMap f₂) (f₁ r)
        exact (congrArg (mapLift f₂) h1).trans h2 }
  let j₂ : AlgebraicClosure F →ₐ[F] AlgebraicClosure L :=
    { toRingHom := mapLift (f₂.comp f₁)
      commutes' := fun r ↦ RingHom.congr_fun (mapLift_comp_algebraMap (f₂.comp f₁)) r }
  obtain ⟨γ, hγ⟩ := conj_of_two_algHoms j₁ j₂
  refine ⟨γ, fun σ ↦ ?_⟩
  have hmul : γ * ((Field.absoluteGaloisGroup.map f₁).comp
      (Field.absoluteGaloisGroup.map f₂)) σ =
      Field.absoluteGaloisGroup.map (f₂.comp f₁) σ * γ := by
    apply gal_ext
    intro y
    apply j₂.injective
    change j₂ (galApply (γ * ((Field.absoluteGaloisGroup.map f₁).comp
        (Field.absoluteGaloisGroup.map f₂)) σ) y) =
      j₂ (galApply (Field.absoluteGaloisGroup.map (f₂.comp f₁) σ * γ) y)
    rw [galApply_mul, galApply_mul, ← hγ]
    change mapLift f₂ (mapLift f₁ (galApply (Field.absoluteGaloisGroup.map f₁
      (Field.absoluteGaloisGroup.map f₂ σ)) y)) =
      mapLift (f₂.comp f₁) (galApply (Field.absoluteGaloisGroup.map (f₂.comp f₁) σ) (galApply γ y))
    rw [mapLift_comm f₁, mapLift_comm f₂, mapLift_comm (f₂.comp f₁)]
    exact congrArg (galApply σ) (hγ y)
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact hmul

lemma map_comp_conj_of_square {F M N L : Type*} [Field F] [Field M] [Field N] [Field L]
    (f₁ : F →+* M) (f₂ : M →+* L) (g₁ : F →+* N) (g₂ : N →+* L)
    (hsq : f₂.comp f₁ = g₂.comp g₁) :
    ∃ γ : Field.absoluteGaloisGroup F, ∀ σ : Field.absoluteGaloisGroup L,
      ((Field.absoluteGaloisGroup.map f₁).comp (Field.absoluteGaloisGroup.map f₂)) σ =
        γ⁻¹ * (((Field.absoluteGaloisGroup.map g₁).comp
          (Field.absoluteGaloisGroup.map g₂)) σ) * γ := by
  obtain ⟨γ₁, h₁⟩ := map_comp_conj f₁ f₂
  obtain ⟨γ₂, h₂⟩ := map_comp_conj g₁ g₂
  refine ⟨γ₂⁻¹ * γ₁, fun σ ↦ ?_⟩
  rw [h₁ σ, hsq, h₂ σ]
  group

-- 4. Bijectivity of AlgebraicClosure F →ₐ[F] M for algebraic extensions
lemma algHom_bijective_of_isAlgebraic {F M : Type*} [Field F] [Field M] [Algebra F M]
    [Algebra.IsAlgebraic F M] (h0 : AlgebraicClosure F →ₐ[F] M) :
    Function.Bijective h0 := by
  refine ⟨h0.injective, fun y ↦ ?_⟩
  have hint : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let p := minpoly F y
  have hmonic : p.Monic := minpoly.monic hint
  have hsplits : (p.map (algebraMap F (AlgebraicClosure F))).Splits :=
    IsAlgClosed.splits _
  have hprod : p.map (algebraMap F (AlgebraicClosure F)) =
      ((p.map (algebraMap F (AlgebraicClosure F))).roots.map
        fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hsplits.eq_prod_roots_of_monic (hmonic.map _)
  have hcomp : h0.toRingHom.comp (algebraMap F (AlgebraicClosure F)) = algebraMap F M :=
    h0.comp_algebraMap
  have hmap : p.map (algebraMap F M) =
      ((p.map (algebraMap F (AlgebraicClosure F))).roots.map
        fun a ↦ Polynomial.X - Polynomial.C (h0 a)).prod := by
    have h1 := congrArg (Polynomial.map h0.toRingHom) hprod
    rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at h1
    refine h1.trans (congrArg Multiset.prod ?_)
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have heval : Polynomial.eval y (p.map (algebraMap F M)) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  rw [hmap, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at heval
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp heval
  refine ⟨a, ?_⟩
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at ha
  exact ha.symm

noncomputable def mapLiftEquiv {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure L :=
  let h0 : AlgebraicClosure F →ₐ[F] AlgebraicClosure L :=
    { toRingHom := mapLift (algebraMap F L)
      commutes' := fun r ↦ by
        have h := RingHom.congr_fun (mapLift_comp_algebraMap (algebraMap F L)) r
        exact h.trans (IsScalarTower.algebraMap_apply F L (AlgebraicClosure L) r).symm }
  letI : Algebra.IsAlgebraic F (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.trans F L (AlgebraicClosure L)
  AlgEquiv.ofBijective h0 (algHom_bijective_of_isAlgebraic h0)

-- 5. Galois group properties for a number field K/ℚ (in Type 0)
section NumberFieldGalois

variable (K : Type) [Field K] [NumberField K]

noncomputable def phiK : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ :=
  Field.absoluteGaloisGroup.map (algebraMap ℚ K)

lemma phiK_injective : Function.Injective (phiK K) := by
  intro σ₁ σ₂ h
  apply gal_ext
  intro y
  obtain ⟨x, rfl⟩ := (mapLiftEquiv (F := ℚ) (L := K)).surjective y
  have h1 := mapLift_comm (algebraMap ℚ K) σ₁ x
  have h2 := mapLift_comm (algebraMap ℚ K) σ₂ x
  change mapLift (algebraMap ℚ K) (galApply (phiK K σ₁) x) =
    galApply σ₁ (mapLift (algebraMap ℚ K) x) at h1
  change mapLift (algebraMap ℚ K) (galApply (phiK K σ₂) x) =
    galApply σ₂ (mapLift (algebraMap ℚ K) x) at h2
  rw [h] at h1
  exact h1.symm.trans h2

noncomputable def embK : K →ₐ[ℚ] AlgebraicClosure ℚ :=
  (mapLiftEquiv (F := ℚ) (L := K)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))

noncomputable def subK : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  (embK K).fieldRange

lemma finrank_subK : Module.finrank ℚ (subK K) = Module.finrank ℚ K :=
  (AlgEquiv.ofInjectiveField (embK K)).symm.toLinearEquiv.finrank_eq

lemma finiteDimensional_subK : FiniteDimensional ℚ (subK K) :=
  (AlgEquiv.ofInjectiveField (embK K)).toLinearEquiv.finiteDimensional

lemma mem_phiK_range_iff (τ : Field.absoluteGaloisGroup ℚ) :
    τ ∈ (phiK K).range ↔ ∀ y ∈ subK K, galApply τ y = y := by
  let g := mapLiftEquiv (F := ℚ) (L := K)
  constructor
  · rintro ⟨σ, rfl⟩ y hy
    obtain ⟨k, rfl⟩ := hy
    change galApply (phiK K σ) (g.symm (algebraMap K (AlgebraicClosure K) k)) =
      g.symm (algebraMap K (AlgebraicClosure K) k)
    apply g.injective
    have hcomm := mapLift_comm (algebraMap ℚ K) σ (g.symm (algebraMap K (AlgebraicClosure K) k))
    change g (galApply (phiK K σ) (g.symm (algebraMap K (AlgebraicClosure K) k))) =
      galApply σ (g (g.symm (algebraMap K (AlgebraicClosure K) k))) at hcomm
    rw [hcomm, g.apply_symm_apply, (galApply σ).commutes k]
  · intro hfix
    let σ_ring : AlgebraicClosure K ≃+* AlgebraicClosure K :=
      (g.symm.trans ((galApply τ).trans g)).toRingEquiv
    let σ : Field.absoluteGaloisGroup K :=
      ({ toRingEquiv := σ_ring
         commutes' := fun k ↦ by
           change g (galApply τ (g.symm (algebraMap K (AlgebraicClosure K) k))) =
             algebraMap K (AlgebraicClosure K) k
           have hk : g.symm (algebraMap K (AlgebraicClosure K) k) ∈ subK K := ⟨k, rfl⟩
           rw [hfix _ hk, g.apply_symm_apply] } : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    refine ⟨σ, ?_⟩
    apply gal_ext
    intro x
    apply g.injective
    have hcomm := mapLift_comm (algebraMap ℚ K) σ x
    change g (galApply (phiK K σ) x) = galApply σ (g x) at hcomm
    change g (galApply (phiK K σ) x) = g (galApply τ x)
    rw [hcomm]
    change g (galApply τ (g.symm (g x))) = g (galApply τ x)
    rw [g.symm_apply_apply]

lemma phiK_range_isOpen : IsOpen ((phiK K).range : Set (Field.absoluteGaloisGroup ℚ)) := by
  have := finiteDimensional_subK K
  have hset : ((phiK K).range : Set (Field.absoluteGaloisGroup ℚ)) =
      ((subK K).fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
    ext τ
    have h1 := mem_phiK_range_iff K τ
    have h2 := IntermediateField.mem_fixingSubgroup_iff (subK K) (galApply τ)
    exact h1.trans h2.symm
  exact hset ▸ IntermediateField.fixingSubgroup_isOpen (subK K)

noncomputable def phiK_quotEquivAlgHom :
    (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) ≃ (subK K →ₐ[ℚ] AlgebraicClosure ℚ) := by
  let f : Field.absoluteGaloisGroup ℚ → (subK K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    fun σ ↦ (galApply σ).toAlgHom.comp (subK K).val
  have hker : ∀ σ₁ σ₂ : Field.absoluteGaloisGroup ℚ,
      f σ₁ = f σ₂ ↔ (QuotientGroup.mk σ₁ : Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) =
        QuotientGroup.mk σ₂ := by
    intro σ₁ σ₂
    rw [QuotientGroup.eq, mem_phiK_range_iff]
    constructor
    · intro h y hy
      have h1 : galApply σ₁ y = galApply σ₂ y := AlgHom.congr_fun h ⟨y, hy⟩
      change (galApply σ₁).symm (galApply σ₂ y) = y
      rw [← h1, AlgEquiv.symm_apply_apply]
    · intro h
      ext ⟨y, hy⟩
      have h1 : (galApply σ₁).symm (galApply σ₂ y) = y := h y hy
      exact (congrArg (galApply σ₁) h1).symm.trans ((galApply σ₁).apply_symm_apply (galApply σ₂ y))
  have hsurj : Function.Surjective f := by
    intro e
    have lift_aux : ∀ {F M : Type} [Field F] [Field M] [IsAlgClosed M] (g : F →+* M),
        ∃ h : AlgebraicClosure F →+* M, ∀ x, h (algebraMap F (AlgebraicClosure F) x) = g x := by
      intro F M _ _ _ g
      letI : Algebra F M := g.toAlgebra
      let h : AlgebraicClosure F →ₐ[F] M := IsAlgClosed.lift
      exact ⟨h.toRingHom, fun x ↦ h.commutes x⟩
    obtain ⟨h_e, hh_e⟩ := lift_aux e.toRingHom
    haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic (subK K) (AlgebraicClosure ℚ) :=
      Algebra.IsAlgebraic.tower_top (K := ℚ) (L := subK K) (A := AlgebraicClosure ℚ)
    let h_inc : AlgebraicClosure (subK K) ≃ₐ[subK K] AlgebraicClosure ℚ :=
      AlgEquiv.ofBijective (IsAlgClosed.lift (R := subK K) (S := AlgebraicClosure (subK K))
        (M := AlgebraicClosure ℚ))
        (algHom_bijective_of_isAlgebraic _)
    let σQ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
      { toRingHom := h_e.comp h_inc.symm.toRingHom
        commutes' := fun r ↦ by
          change h_e (h_inc.symm (algebraMap ℚ (AlgebraicClosure ℚ) r)) =
            algebraMap ℚ (AlgebraicClosure ℚ) r
          have h1 : algebraMap ℚ (AlgebraicClosure ℚ) r =
              algebraMap (subK K) (AlgebraicClosure ℚ) (algebraMap ℚ (subK K) r) := rfl
          rw [h1, h_inc.symm.commutes, hh_e]
          exact e.commutes r }
    have hbij : Function.Bijective σQ := by
      refine ⟨σQ.injective, fun y ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := conj_of_two_algHoms (AlgHom.id ℚ (AlgebraicClosure ℚ)) σQ
      exact ⟨galApply γ y, (hγ y).symm⟩
    refine ⟨AlgEquiv.ofBijective σQ hbij, ?_⟩
    ext ⟨y, hy⟩
    change h_e (h_inc.symm (algebraMap (subK K) (AlgebraicClosure ℚ) ⟨y, hy⟩)) = e ⟨y, hy⟩
    rw [h_inc.symm.commutes, hh_e]
    rfl
  let liftF : (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) →
      (subK K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    Quotient.lift f fun a b hab ↦ by
      have hab' : (QuotientGroup.mk a : Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) =
          QuotientGroup.mk b := Quotient.sound hab
      exact (hker a b).mpr hab'
  refine Equiv.ofBijective liftF ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h σ₁ =>
      induction q₂ using Quotient.inductionOn with
      | h σ₂ =>
        exact (hker σ₁ σ₂).mp h
  · intro e
    obtain ⟨σ, rfl⟩ := hsurj e
    exact ⟨QuotientGroup.mk σ, rfl⟩

lemma phiK_finite_quotient : Finite (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) := by
  have := finiteDimensional_subK K
  have : Finite (subK K →ₐ[ℚ] AlgebraicClosure ℚ) := inferInstance
  exact Finite.of_equiv _ (phiK_quotEquivAlgHom K).symm

lemma phiK_index_eq_finrank [Fintype (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range)] :
    Fintype.card (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) = Module.finrank ℚ K := by
  have := finiteDimensional_subK K
  rw [Fintype.card_eq_nat_card, Nat.card_congr (phiK_quotEquivAlgHom K)]
  rw [AlgHom.natCard_of_splits ℚ (subK K) (AlgebraicClosure ℚ)
    (fun x ↦ IsAlgClosed.splits _)]
  exact finrank_subK K

noncomputable def phiK_homeoRange :
    Field.absoluteGaloisGroup K ≃ₜ (phiK K).range := by
  have := compactSpace_absoluteGaloisGroup K
  have := t2Space_absoluteGaloisGroup ℚ
  let e : Field.absoluteGaloisGroup K ≃ (phiK K).range :=
    Equiv.ofBijective (fun σ ↦ ⟨phiK K σ, ⟨σ, rfl⟩⟩)
      ⟨fun _ _ h ↦ phiK_injective K (congrArg Subtype.val h),
       fun ⟨_, ⟨σ, hσ⟩⟩ ↦ ⟨σ, Subtype.ext hσ⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_induced_rng.2 (phiK K).continuous)

lemma phiK_homeoRange_symm_right (x : (phiK K).range) :
    phiK K ((phiK_homeoRange K).symm x) = x.1 :=
  congrArg Subtype.val ((phiK_homeoRange K).apply_symm_apply x)

-- 6. TopRep isomorphism res (phiK K) E.galoisRepresentation ≅ (E.baseChange K).galoisRepresentation
open scoped Classical in
noncomputable def pointEqEquiv {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

lemma baseChange_baseChange_eq (E : WeierstrassCurve.Affine ℚ) :
    E.baseChange (AlgebraicClosure K) = (E.baseChange K).baseChange (AlgebraicClosure K) := by
  have h := (WeierstrassCurve.map_map (W := E) (algebraMap ℚ K)
    (algebraMap K (AlgebraicClosure K))).symm
  rw [← IsScalarTower.algebraMap_eq ℚ K (AlgebraicClosure K)] at h
  exact h

open scoped Classical in
lemma pointEqEquiv_map (E : WeierstrassCurve.Affine ℚ)
    (σ : Field.absoluteGaloisGroup K) (P : (E.baseChange (AlgebraicClosure K)).Point) :
    WeierstrassCurve.Affine.Point.map (W' := E.baseChange K) (galApply σ).toAlgHom
        (pointEqEquiv (baseChange_baseChange_eq K E) P) =
      pointEqEquiv (baseChange_baseChange_eq K E)
        (WeierstrassCurve.Affine.Point.map (W' := E) ((galApply σ).restrictScalars ℚ).toAlgHom P) := by
  cases P with
  | zero =>
    have h := baseChange_baseChange_eq K E
    cases h
    rfl
  | some x y hp =>
    have h := baseChange_baseChange_eq K E
    cases h
    rfl

open scoped Classical in
noncomputable def galoisRepAddEquiv (E : WeierstrassCurve.Affine ℚ) :
    (E.baseChange (AlgebraicClosure ℚ)).Point ≃+
      ((E.baseChange K).baseChange (AlgebraicClosure K)).Point :=
  let g := mapLiftEquiv (F := ℚ) (L := K)
  let e1 : (E.baseChange (AlgebraicClosure ℚ)).Point ≃+
      (E.baseChange (AlgebraicClosure K)).Point :=
    { toFun := WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom
      invFun := WeierstrassCurve.Affine.Point.map (W' := E) g.symm.toAlgHom
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.map_some, AlgEquiv.coe_toAlgHom,
            g.symm_apply_apply]
      right_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.map_some, AlgEquiv.coe_toAlgHom,
            g.apply_symm_apply]
      map_add' := map_add (WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom) }
  e1.trans (pointEqEquiv (baseChange_baseChange_eq K E))

open scoped Classical in
lemma galoisRepAddEquiv_comm (E : WeierstrassCurve.Affine ℚ)
    (σ : Field.absoluteGaloisGroup K) (P : (E.baseChange (AlgebraicClosure ℚ)).Point) :
    galoisRepAddEquiv K E
        (WeierstrassCurve.Affine.Point.map (W' := E) (galApply (phiK K σ)).toAlgHom P) =
      WeierstrassCurve.Affine.Point.map (W' := E.baseChange K) (galApply σ).toAlgHom
        (galoisRepAddEquiv K E P) := by
  let g := mapLiftEquiv (F := ℚ) (L := K)
  change pointEqEquiv (baseChange_baseChange_eq K E)
      (WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := E) (galApply (phiK K σ)).toAlgHom P)) =
    WeierstrassCurve.Affine.Point.map (W' := E.baseChange K) (galApply σ).toAlgHom
      (pointEqEquiv (baseChange_baseChange_eq K E)
        (WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P))
  rw [pointEqEquiv_map]
  congr 1
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [WeierstrassCurve.Affine.Point.map_some, AlgEquiv.coe_toAlgHom,
      AlgEquiv.restrictScalars_apply]
    congr 1 <;> exact mapLift_comm (algebraMap ℚ K) σ _

open scoped Classical in
noncomputable def galoisRepIso (E : WeierstrassCurve.Affine ℚ) :
    res (phiK K : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
        E.galoisRepresentation ≅ (E.baseChange K).galoisRepresentation := by
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  letI : TopologicalSpace ((E.baseChange K).baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology ((E.baseChange K).baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  haveI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  haveI : DiscreteTopology (E.baseChange K).galoisRepresentation := ⟨rfl⟩
  let e := galoisRepAddEquiv K E
  let fwd : res (phiK K : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
      E.galoisRepresentation ⟶ (E.baseChange K).galoisRepresentation :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := e.toAddMonoidHom.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ ↦ by
          ext P
          exact galoisRepAddEquiv_comm K E σ P }
  let bwd : (E.baseChange K).galoisRepresentation ⟶
      res (phiK K : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
        E.galoisRepresentation :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := e.symm.toAddMonoidHom.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ ↦ by
          ext Q
          apply e.injective
          change e (e.symm (WeierstrassCurve.Affine.Point.map (W' := E.baseChange K)
              (galApply σ).toAlgHom Q)) =
            e (WeierstrassCurve.Affine.Point.map (W' := E)
              (galApply (phiK K σ)).toAlgHom (e.symm Q))
          rw [e.apply_symm_apply, galoisRepAddEquiv_comm, e.apply_symm_apply] }
  exact
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        apply TopRep.hom_ext
        ext P
        exact e.symm_apply_apply P
      inv_hom_id := by
        apply TopRep.hom_ext
        ext Q
        exact e.apply_symm_apply Q }

-- 7. Cohomology isomorphism preserves kernels of restriction maps
lemma map_eq_of_eq {k : Type*} [Ring k] [TopologicalSpace k]
    {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {α β : A →ₜ* B} (h : α = β) {X : TopRep k B} {Y : TopRep k A}
    (f : res (α : A →* B) X ⟶ Y) (g : res (β : A →* B) X ⟶ Y)
    (hfg : ∀ x : X, f.hom x = g.hom x) :
    ContinuousCohomology.map α f 1 = ContinuousCohomology.map β g 1 := by
  subst h
  congr 1
  apply TopRep.hom_ext
  exact ContIntertwiningMap.ext (ContinuousLinearMap.ext hfg)

lemma congr_topModule_comp' {k : Type*} [Ring k] [TopologicalSpace k]
    {M N P Q : TopModuleCat k}
    {f₁ : M ⟶ N} {g₁ : N ⟶ Q} {f₂ : M ⟶ P} {g₂ : P ⟶ Q}
    (h : CategoryStruct.comp f₁ g₁ = CategoryStruct.comp f₂ g₂) (x : M) :
    g₁.hom (f₁.hom x) = g₂.hom (f₂.hom x) :=
  ConcreteCategory.congr_hom h x

lemma congr_topModule_comp_id {k : Type*} [Ring k] [TopologicalSpace k]
    {M N : TopModuleCat k}
    {f : M ⟶ N} {g : N ⟶ M} (h : CategoryStruct.comp f g = 𝟙 M) (x : M) :
    g.hom (f.hom x) = x := by
  have h1 := ConcreteCategory.congr_hom h x
  simpa using h1

lemma map_id_comp_inv {k : Type*} [Ring k] [TopologicalSpace k]
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {A B : TopRep k D} (f : res (ContinuousMonoidHom.id D : D →* D) A ⟶ B)
    (g : res (ContinuousMonoidHom.id D : D →* D) B ⟶ A)
    (hfg : ∀ a : A, g.hom (f.hom a) = a) :
    CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id D) f 1)
      (ContinuousCohomology.map (ContinuousMonoidHom.id D) g 1) =
      𝟙 (continuousCohomology 1 A) := by
  have h := ContinuousCohomology.map_comp (ContinuousMonoidHom.id D) (ContinuousMonoidHom.id D) f g 1
  have hid : (ContinuousMonoidHom.id D).comp (ContinuousMonoidHom.id D) = ContinuousMonoidHom.id D := by
    ext d; rfl
  refine h.symm.trans ((map_eq_of_eq (X := A) (Y := A) hid _ (𝟙 A) hfg).trans
    (ContinuousCohomology.map_id A 1))

lemma map_iso_ker_iff {k : Type*} [Ring k] [TopologicalSpace k]
    {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {X Y : TopRep k G} (e : X ≅ Y) (ψ : D →ₜ* G) (x : continuousCohomology 1 X) :
    (ContinuousCohomology.map ψ (𝟙 _) 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id G) e.hom 1).hom x) = 0 ↔
      (ContinuousCohomology.map ψ (𝟙 _) 1).hom x = 0 := by
  let eh : res (ContinuousMonoidHom.id D : D →* D) (res (ψ : D →* G) X) ⟶ res (ψ : D →* G) Y :=
    (resFunctor (ψ : D →* G)).map e.hom
  let ei : res (ContinuousMonoidHom.id D : D →* D) (res (ψ : D →* G) Y) ⟶ res (ψ : D →* G) X :=
    (resFunctor (ψ : D →* G)).map e.inv
  have hcomp1 : CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) e.hom 1)
      (ContinuousCohomology.map ψ (𝟙 _) 1) =
      CategoryStruct.comp
        (ContinuousCohomology.map ψ (𝟙 _) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id D) eh 1) := by
    have hL := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) ψ e.hom (𝟙 _) 1
    have hR := ContinuousCohomology.map_comp ψ (ContinuousMonoidHom.id D) (𝟙 _) eh 1
    refine hL.symm.trans ((map_eq_of_eq (X := X) (Y := res (ψ : D →* G) Y) ?_ _ _ ?_).trans hR)
    · ext d; rfl
    · intro v; rfl
  have hval : (ContinuousCohomology.map ψ (𝟙 _) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id G) e.hom 1).hom x) =
      (ContinuousCohomology.map (ContinuousMonoidHom.id D) eh 1).hom
        ((ContinuousCohomology.map ψ (𝟙 _) 1).hom x) :=
    congr_topModule_comp' hcomp1 x
  rw [hval]
  have hinv := map_id_comp_inv (A := res (ψ : D →* G) X) (B := res (ψ : D →* G) Y) eh ei
    (fun v ↦ congrArg (fun m : X ⟶ X ↦ m.hom v) e.hom_inv_id)
  constructor
  · intro h0
    have h2 := congr_topModule_comp_id hinv ((ContinuousCohomology.map ψ (𝟙 _) 1).hom x)
    rw [h0, map_zero] at h2
    exact h2.symm
  · intro h0
    rw [h0, map_zero]

-- 8. Mackey conjugation lemma: θγ is conjugate to (map e_γ').comp κ

end NumberFieldGalois

end Part2_Galois

section Part3_Places
open NumberField IsDedekindDomain HeightOneSpectrum WithZeroMulInt WithZero

variable (K : Type) [Field K] [NumberField K]

-- Helper: bijectivity of AlgebraicClosure F →ₐ[F] M for algebraic extensions

-- Helper: finite-dimensionality of adjoin L (range e)

-- Helper: nonarchimedean bound on finite sums

-- Helper: continuous extension of a ring hom F →+* B from WithVal (v.valuation F) to v.adicCompletion F
lemma exists_adicCompletion_extension {F : Type} [Field F] [NumberField F]
    {B : Type} [NormedField B] [CompleteSpace B]
    (v : HeightOneSpectrum (𝓞 F)) (e : F →+* B)
    (hle1 : ∀ x : F, v.valuation F x ≤ 1 → ‖e x‖ ≤ 1)
    (hπ : ∃ π : 𝓞 F, v.valuation F (algebraMap (𝓞 F) F π) = exp (-1 : ℤ) ∧
      ‖e (algebraMap (𝓞 F) F π)‖ < 1) :
    ∃ f : v.adicCompletion F →+* B, f.comp (algebraMap F (v.adicCompletion F)) = e := by
  obtain ⟨π, hπ_val, hπ_norm⟩ := hπ
  have hπ_ne : algebraMap (𝓞 F) F π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ_val
    exact WithZero.zero_ne_coe hπ_val
  let g : WithVal (v.valuation F) →+* B :=
    e.comp (WithVal.equiv (v.valuation F)).toRingHom
  have hg_cont : Continuous g := by
    apply continuous_of_continuousAt_zero g.toAddMonoidHom
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ_norm
    have hpow_ne : ((WithVal.equiv (v.valuation F)).symm ((algebraMap (𝓞 F) F π) ^ n) :
        WithVal (v.valuation F)) ≠ 0 := by
      intro h0
      have h1 := congrArg (WithVal.equiv (v.valuation F)) h0
      simp only [RingEquiv.apply_symm_apply, map_zero] at h1
      exact pow_ne_zero n hπ_ne h1
    have hval_pow_ne : Valued.v.restrict
        ((WithVal.equiv (v.valuation F)).symm ((algebraMap (𝓞 F) F π) ^ n)) ≠ 0 := by
      intro h0
      have h1 : (Valued.v ((WithVal.equiv (v.valuation F)).symm
          ((algebraMap (𝓞 F) F π) ^ n)) : ℤᵐ⁰) = 0 := by
        simpa [Valuation.restrict_eq_zero_iff] using h0
      have h2 : v.valuation F ((algebraMap (𝓞 F) F π) ^ n) = 0 := h1
      rw [map_pow, hπ_val] at h2
      exact pow_ne_zero n WithZero.coe_ne_zero h2
    let γ : (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v : Valuation (WithVal (v.valuation F)) ℤᵐ⁰)))ˣ :=
      Units.mk0 (Valued.v.restrict ((WithVal.equiv (v.valuation F)).symm ((algebraMap (𝓞 F) F π) ^ n)))
        hval_pow_ne
    rw [Filter.Eventually, Valued.mem_nhds_zero]
    refine ⟨γ, fun x hx ↦ ?_⟩
    set q : F := WithVal.equiv (v.valuation F) x
    have hq_val : v.valuation F q < v.valuation F ((algebraMap (𝓞 F) F π) ^ n) := by
      change Valued.v.restrict x <
        Valued.v.restrict ((WithVal.equiv (v.valuation F)).symm ((algebraMap (𝓞 F) F π) ^ n)) at hx
      rwa [Valuation.restrict_lt_iff] at hx
    have hquot : v.valuation F (q / (algebraMap (𝓞 F) F π) ^ n) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hq_val.le zero_le
    have hnorm_quot : ‖e (q / (algebraMap (𝓞 F) F π) ^ n)‖ ≤ 1 := hle1 _ hquot
    change dist (e q) 0 < ε
    rw [dist_zero_right]
    have hmul : q = (q / (algebraMap (𝓞 F) F π) ^ n) * (algebraMap (𝓞 F) F π) ^ n :=
      (div_mul_cancel₀ q (pow_ne_zero n hπ_ne)).symm
    rw [hmul, map_mul, map_pow, norm_mul, norm_pow]
    calc ‖e (q / (algebraMap (𝓞 F) F π) ^ n)‖ * ‖e (algebraMap (𝓞 F) F π)‖ ^ n
        ≤ 1 * ‖e (algebraMap (𝓞 F) F π)‖ ^ n :=
          mul_le_mul_of_nonneg_right hnorm_quot (pow_nonneg (norm_nonneg _) n)
      _ = ‖e (algebraMap (𝓞 F) F π)‖ ^ n := one_mul _
      _ < ε := hn
  let f : v.adicCompletion F →+* B :=
    (UniformSpace.Completion.extensionHom g hg_cont).comp
      (HeightOneSpectrum.adicCompletion.equiv F v).toRingHom
  refine ⟨f, ?_⟩
  apply RingHom.ext
  intro q
  change UniformSpace.Completion.extensionHom g hg_cont
      (HeightOneSpectrum.adicCompletion.equiv F v (algebraMap F (v.adicCompletion F) q)) = e q
  have hcoe : HeightOneSpectrum.adicCompletion.equiv F v (algebraMap F (v.adicCompletion F) q) =
      ((WithVal.equiv (v.valuation F)).symm q : UniformSpace.Completion (WithVal (v.valuation F))) := by
    change HeightOneSpectrum.adicCompletion.equiv F v (FinitePlace.embedding v q) = _
    simp [FinitePlace.embedding]
    rfl
  rw [hcoe, UniformSpace.Completion.extensionHom_coe]
  simp [g]

-- Direction 1a: Infinite place for res
lemma exists_inf_completion_map (w : InfinitePlace K) :
    ∃ (v : InfinitePlace ℚ) (f : v.Completion →+* w.Completion),
      f.comp (algebraMap ℚ v.Completion) =
        (algebraMap K w.Completion).comp (algebraMap ℚ K) := by
  let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
  have : w.LiesOver v := ⟨rfl⟩
  open NumberField.LiesOver in
  refine ⟨v, NumberField.LiesOver.completionMap (v := v) (w := w), ?_⟩
  apply RingHom.ext
  intro q
  change algebraMap v.Completion w.Completion (algebraMap ℚ v.Completion q) =
    algebraMap K w.Completion (algebraMap ℚ K q)
  rw [← IsScalarTower.algebraMap_apply ℚ v.Completion w.Completion,
    ← IsScalarTower.algebraMap_apply ℚ K w.Completion]

-- Direction 1b: Finite place for res
lemma exists_fin_completion_map (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (f : v.adicCompletion ℚ →+* w.adicCompletion K),
      f.comp (algebraMap ℚ (v.adicCompletion ℚ)) =
        (algebraMap K (w.adicCompletion K)).comp (algebraMap ℚ K) := by
  let ι : 𝓞 ℚ →+* 𝓞 K := algebraMap (𝓞 ℚ) (𝓞 K)
  let P : Ideal (𝓞 ℚ) := w.asIdeal.comap ι
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap ι
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hn_pos : 1 < Ideal.absNorm w.asIdeal := HeightOneSpectrum.one_lt_absNorm w
    have hn_mem : (Ideal.absNorm w.asIdeal : 𝓞 K) ∈ w.asIdeal :=
      Ideal.absNorm_mem w.asIdeal
    have hn_in_P : (Ideal.absNorm w.asIdeal : 𝓞 ℚ) ∈ P := by
      change ι (Ideal.absNorm w.asIdeal : 𝓞 ℚ) ∈ w.asIdeal
      simpa using hn_mem
    rw [hbot, Ideal.mem_bot] at hn_in_P
    have hn_zero : (Ideal.absNorm w.asIdeal : ℕ) = 0 := by exact_mod_cast hn_in_P
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨P, hP_prime, hP_ne_bot⟩
  let e : ℚ →+* w.adicCompletion K := (algebraMap K (w.adicCompletion K)).comp (algebraMap ℚ K)
  have htower : ∀ a : 𝓞 ℚ, algebraMap ℚ K (algebraMap (𝓞 ℚ) ℚ a) = algebraMap (𝓞 K) K (ι a) := by
    intro a
    rw [← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ K, ← IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) K]
  have hle1 : ∀ q : ℚ, v.valuation ℚ q ≤ 1 → ‖e q‖ ≤ 1 := by
    intro q hq
    have hq_mem : q ∈ v.valuationSubringAtPrime ℚ := by
      rw [v.valuationSubringAtPrime_eq_valuationSubring]
      exact hq
    obtain ⟨a, b, hb, rfl⟩ := hq_mem
    have hιb_not_mem : ι b ∉ w.asIdeal := hb
    have hw_a : w.valuation K (algebraMap ℚ K (algebraMap (𝓞 ℚ) ℚ a)) ≤ 1 := by
      rw [htower a]
      exact w.valuation_le_one (ι a)
    have hw_b : w.valuation K (algebraMap ℚ K (algebraMap (𝓞 ℚ) ℚ b)) = 1 := by
      rw [htower b, w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
      exact hιb_not_mem
    have hw_q : w.valuation K (algebraMap ℚ K (algebraMap (𝓞 ℚ) ℚ a * (algebraMap (𝓞 ℚ) ℚ b)⁻¹)) ≤ 1 := by
      rw [map_mul, map_inv₀, map_mul, map_inv₀, hw_b, inv_one, mul_one]
      exact hw_a
    change ‖FinitePlace.embedding w (algebraMap ℚ K _)‖ ≤ 1
    rw [FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
    exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w)).mpr hw_q
  obtain ⟨π, hπ_val⟩ := v.valuation_exists_uniformizer' ℚ
  have hπ_in_v : π ∈ v.asIdeal := (v.valuation_lt_one_iff_mem π).mp (by
    rw [hπ_val]; exact WithZero.coe_lt_coe.mpr (by decide))
  have hπ_norm : ‖e (algebraMap (𝓞 ℚ) ℚ π)‖ < 1 := by
    change ‖FinitePlace.embedding w (algebraMap ℚ K (algebraMap (𝓞 ℚ) ℚ π))‖ < 1
    rw [FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, htower π]
    have hw_lt : w.valuation K (algebraMap (𝓞 K) K (ι π)) < 1 :=
      (w.valuation_lt_one_iff_mem (ι π)).mpr hπ_in_v
    exact_mod_cast WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w) hw_lt
  obtain ⟨f, hf⟩ := exists_adicCompletion_extension v e hle1 ⟨π, hπ_val, hπ_norm⟩
  exact ⟨v, f, hf⟩

-- Direction 2a: Infinite place for cor

-- Direction 2b: Helper on an abstract complete nonarchimedean normed field B

-- Direction 2b: Finite place for cor

end Part3_Places

section Part4_Assembly

open CategoryTheory ContinuousCohomology TopRep NumberField IsDedekindDomain HeightOneSpectrum

lemma map_comp_eq_zero_iff {k : Type*} [Ring k] [TopologicalSpace k]
    {A B C : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (α : B →ₜ* C) (β : A →ₜ* B) (X : TopRep k C) (x : continuousCohomology 1 X) :
    (ContinuousCohomology.map β (𝟙 _) 1).hom ((ContinuousCohomology.map α (𝟙 _) 1).hom x) = 0 ↔
      (ContinuousCohomology.map (α.comp β) (𝟙 _) 1).hom x = 0 := by
  have hcomp := ContinuousCohomology.map_comp (X := X) α β (𝟙 _) (𝟙 _) 1
  have h2 : CategoryStruct.comp (ContinuousCohomology.map α (𝟙 _) 1)
      (ContinuousCohomology.map β (𝟙 _) 1) =
      ContinuousCohomology.map (α.comp β) (𝟙 _) 1 :=
    hcomp.symm.trans (map_eq_of_eq (X := X) (Y := res ((α.comp β : A →ₜ* C) : A →* C) X)
      rfl _ _ fun _ ↦ rfl)
  have hval : (ContinuousCohomology.map β (𝟙 _) 1).hom
      ((ContinuousCohomology.map α (𝟙 _) 1).hom x) =
      (ContinuousCohomology.map (α.comp β) (𝟙 _) 1).hom x :=
    ConcreteCategory.congr_hom h2 x
  constructor
  · intro h
    exact hval.symm.trans h
  · intro h
    exact hval.trans h

lemma map_comp_vanish {k : Type*} [Ring k] [TopologicalSpace k]
    {A B C : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (α : B →ₜ* C) (β : A →ₜ* B) (X : TopRep k C) (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map α (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map (α.comp β) (𝟙 _) 1).hom x = 0 := by
  rw [← map_comp_eq_zero_iff, hx, map_zero]

lemma res_mem_inf (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : ∀ v : InfinitePlace ℚ,
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion))
        (𝟙 _) 1).hom x = 0)
    (w : InfinitePlace K) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K w.Completion))
      (𝟙 _) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (galoisRepIso K E).hom 1).hom
        ((ContinuousCohomology.map (phiK K) (𝟙 _) 1).hom x)) = 0 := by
  have : LocallyCompactSpace (Field.absoluteGaloisGroup ℚ) :=
    locallyCompactSpace_absoluteGaloisGroup ℚ
  have : CharZero w.Completion :=
    charZero_of_injective_algebraMap (algebraMap K w.Completion).injective
  have : LocallyCompactSpace (Field.absoluteGaloisGroup w.Completion) :=
    locallyCompactSpace_absoluteGaloisGroup w.Completion
  obtain ⟨v, f, hf⟩ := exists_inf_completion_map K w
  rw [map_iso_ker_iff (galoisRepIso K E)
    (Field.absoluteGaloisGroup.map (algebraMap K w.Completion))]
  rw [map_comp_eq_zero_iff]
  obtain ⟨γ, hγ⟩ := map_comp_conj_of_square (algebraMap ℚ K) (algebraMap K w.Completion)
    (algebraMap ℚ v.Completion) f hf.symm
  have hγ' : ∀ σ, ((phiK K).comp (Field.absoluteGaloisGroup.map (algebraMap K w.Completion))) σ =
      γ⁻¹ * ((Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)).comp
        (Field.absoluteGaloisGroup.map f)) σ * γ := hγ
  rw [ker_map_eq_of_conj E.galoisRepresentation γ hγ']
  exact map_comp_vanish (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion))
    (Field.absoluteGaloisGroup.map f) E.galoisRepresentation x (hx v)

lemma res_mem_fin (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)))
        (𝟙 _) 1).hom x = 0)
    (w : HeightOneSpectrum (𝓞 K)) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K (w.adicCompletion K)))
      (𝟙 _) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (galoisRepIso K E).hom 1).hom
        ((ContinuousCohomology.map (phiK K) (𝟙 _) 1).hom x)) = 0 := by
  have : LocallyCompactSpace (Field.absoluteGaloisGroup ℚ) :=
    locallyCompactSpace_absoluteGaloisGroup ℚ
  have : CharZero (w.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
  have : LocallyCompactSpace (Field.absoluteGaloisGroup (w.adicCompletion K)) :=
    locallyCompactSpace_absoluteGaloisGroup (w.adicCompletion K)
  obtain ⟨v, f, hf⟩ := exists_fin_completion_map K w
  rw [map_iso_ker_iff (galoisRepIso K E)
    (Field.absoluteGaloisGroup.map (algebraMap K (w.adicCompletion K)))]
  rw [map_comp_eq_zero_iff]
  obtain ⟨γ, hγ⟩ := map_comp_conj_of_square (algebraMap ℚ K) (algebraMap K (w.adicCompletion K))
    (algebraMap ℚ (v.adicCompletion ℚ)) f hf.symm
  have hγ' : ∀ σ,
      ((phiK K).comp (Field.absoluteGaloisGroup.map (algebraMap K (w.adicCompletion K)))) σ =
      γ⁻¹ * ((Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))).comp
        (Field.absoluteGaloisGroup.map f)) σ * γ := hγ
  rw [ker_map_eq_of_conj E.galoisRepresentation γ hγ']
  exact map_comp_vanish (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)))
    (Field.absoluteGaloisGroup.map f) E.galoisRepresentation x (hx v)

end Part4_Assembly

end OMA.B8Proof

namespace OMA.B8Proof

section StepR2H1

open CategoryTheory ContinuousCohomology TopRep NumberField IsDedekindDomain HeightOneSpectrum

-- The global pair built inside res_cor_tateShafarevich, before it is restricted to Sha: the same
-- construction, stopped at the H1-level statement (cor after res is the degree, res keeps Sha).
lemma res_cor_H1_global (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine ℚ) :
    ∃ (resH : continuousCohomology 1 E.galoisRepresentation →+
        continuousCohomology 1 (E.baseChange K).galoisRepresentation)
      (corH : continuousCohomology 1 (E.baseChange K).galoisRepresentation →+
        continuousCohomology 1 E.galoisRepresentation),
      (∀ x, corH (resH x) = Module.finrank ℚ K • x) ∧
      (∀ x ∈ E.tateShafarevich, resH x ∈ (E.baseChange K).tateShafarevich) := by
  classical
  have hφ_inj : Function.Injective (phiK K) := phiK_injective K
  have hφ_open : IsOpen ((phiK K).range : Set (Field.absoluteGaloisGroup ℚ)) := phiK_range_isOpen K
  have : Finite (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) := phiK_finite_quotient K
  let _ : Fintype (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) := Fintype.ofFinite _
  have : LocallyCompactSpace (Field.absoluteGaloisGroup ℚ) :=
    locallyCompactSpace_absoluteGaloisGroup ℚ
  have : LocallyCompactSpace (Field.absoluteGaloisGroup K) :=
    locallyCompactSpace_absoluteGaloisGroup K
  let s : (Field.absoluteGaloisGroup ℚ ⧸ (phiK K).range) → Field.absoluteGaloisGroup ℚ :=
    Quotient.out
  have hs : ∀ x, QuotientGroup.mk (s x) = x := Quotient.out_eq
  let invFun : (phiK K).range → Field.absoluteGaloisGroup K := (phiK_homeoRange K).symm
  have hinv_cont : Continuous invFun := (phiK_homeoRange K).symm.continuous
  have hinv_right : ∀ x : (phiK K).range, phiK K (invFun x) = x.1 := phiK_homeoRange_symm_right K
  have hinv_left : ∀ h : Field.absoluteGaloisGroup K, invFun ⟨phiK K h, ⟨h, rfl⟩⟩ = h :=
    fun h ↦ (phiK_homeoRange K).symm_apply_apply h
  have hinv_mul : ∀ x y : (phiK K).range, invFun (x * y) = invFun x * invFun y := fun x y ↦ by
    apply hφ_inj
    rw [map_mul, hinv_right, hinv_right, hinv_right]
    rfl
  obtain ⟨ρ, hρ⟩ := exists_retraction_of_isOpen (phiK K) hφ_open invFun hinv_cont hinv_left hinv_mul
  let eIso := galoisRepIso K E
  let eHom : res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K) : _ →* _)
      (res (phiK K : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
        E.galoisRepresentation) ⟶ (E.baseChange K).galoisRepresentation := eIso.hom
  let eInv : res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K) : _ →* _)
      (E.baseChange K).galoisRepresentation ⟶
      res (phiK K : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
        E.galoisRepresentation := eIso.inv
  let isoFwd := ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
    eHom 1
  let isoBwd := ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
    eInv 1
  have hiso_left : ∀ y : continuousCohomology 1
      (res (phiK K : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
        E.galoisRepresentation),
      isoBwd.hom (isoFwd.hom y) = y := fun y ↦ by
    have hinv := map_id_comp_inv eHom eInv
      (fun pt ↦ congrArg (fun m ↦ m.hom pt) eIso.hom_inv_id)
    exact congr_topModule_comp_id hinv y
  let resH1 : continuousCohomology 1 E.galoisRepresentation →+
      continuousCohomology 1 (E.baseChange K).galoisRepresentation :=
    isoFwd.hom.toAddMonoidHom.comp (ContinuousCohomology.map (phiK K) (𝟙 _) 1).hom.toAddMonoidHom
  let corH1 : continuousCohomology 1 (E.baseChange K).galoisRepresentation →+
      continuousCohomology 1 E.galoisRepresentation :=
    (corMap (phiK K) s hs ρ hρ E.galoisRepresentation).hom.toAddMonoidHom.comp
      isoBwd.hom.toAddMonoidHom
  have hcor_res : ∀ x, corH1 (resH1 x) = Module.finrank ℚ K • x := by
    intro x
    change (corMap (phiK K) s hs ρ hρ E.galoisRepresentation).hom
      (isoBwd.hom (isoFwd.hom ((ContinuousCohomology.map (phiK K) (𝟙 _) 1).hom x))) = _
    rw [hiso_left, corMap_comp_res, phiK_index_eq_finrank K]
  have hres_mem : ∀ x ∈ E.tateShafarevich, resH1 x ∈ (E.baseChange K).tateShafarevich := by
    intro x hx
    rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf,
      ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich] at hx ⊢
    exact ⟨fun w ↦ res_mem_inf K E x hx.1 w, fun w ↦ res_mem_fin K E x hx.2 w⟩
  exact ⟨resH1, corH1, hcor_res, hres_mem⟩

end StepR2H1

end OMA.B8Proof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2.H1 := by
  intro K _ _ E _
  exact OMA.B8Proof.res_cor_H1_global K E
