-- Author: @thijsmissiaen
-- Agent: antigravity
-- Model: Gemini 4 Neon

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1

/-!
Restriction map on the Tate–Shafarevich group of a rational elliptic curve under a finite
extension `L / ℚ`, with kernel annihilated by `Module.finrank ℚ L` via continuous corestriction.
-/

namespace OMA.WeakBSDRestriction

open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open NumberField IsDedekindDomain

/- ### Part 1: Homological helper in `TopModuleCat` -/

section HomologyHelper

variable {k : Type} [CommRing k] [TopologicalSpace k]

private lemma mono_injective_topModuleCat [DiscreteTopology k]
    {M N : TopModuleCat.{0} k} (f : M ⟶ N) [Mono f] :
    Function.Injective f.hom := by
  intro x y hxy
  have hsub : f.hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  let g : TopModuleCat.of k k ⟶ M :=
    TopModuleCat.ofHom ⟨LinearMap.toSpanSingleton k M (x - y), continuous_of_discreteTopology⟩
  have hcomp : CategoryStruct.comp g f = 0 := by
    ext
    change f.hom ((1 : k) • (x - y)) = 0
    rw [one_smul, hsub]
  have hg : g = 0 := (cancel_mono f).mp (hcomp.trans (Limits.zero_comp).symm)
  have h1 : g.hom (1 : k) = 0 := by rw [hg]; rfl
  change (1 : k) • (x - y) = 0 at h1
  rw [one_smul, sub_eq_zero] at h1
  exact h1

private lemma homologyMap_eq_of_coboundary [DiscreteTopology k]
    {C₁ C₂ : CochainComplex (TopModuleCat.{0} k) ℕ} (F G : C₁ ⟶ C₂)
    (h : ∀ f : C₁.X 1, (C₁.d 1 2).hom f = 0 →
      ∃ b : C₂.X 0, (F.f 1).hom f - (G.f 1).hom f = (C₂.d 0 1).hom b) :
    HomologicalComplex.homologyMap F 1 = HomologicalComplex.homologyMap G 1 := by
  have : Epi (C₁.homologyπ 1) := inferInstance
  apply (cancel_epi (C₁.homologyπ 1)).mp
  rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality]
  ext c
  let f : C₁.X 1 := (C₁.iCycles 1).hom c
  have hf : (C₁.d 1 2).hom f = 0 := by
    change (CategoryStruct.comp (C₁.iCycles 1) (C₁.d 1 2)).hom c = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  obtain ⟨b, hb⟩ := h f hf
  have hcyc : (HomologicalComplex.cyclesMap F 1).hom c -
      (HomologicalComplex.cyclesMap G 1).hom c = (C₂.toCycles 0 1).hom b := by
    apply mono_injective_topModuleCat (C₂.iCycles 1)
    rw [map_sub]
    have hF : (C₂.iCycles 1).hom ((HomologicalComplex.cyclesMap F 1).hom c) = (F.f 1).hom f := by
      change (CategoryStruct.comp (HomologicalComplex.cyclesMap F 1) (C₂.iCycles 1)).hom c =
        (CategoryStruct.comp (C₁.iCycles 1) (F.f 1)).hom c
      rw [HomologicalComplex.cyclesMap_i]
    have hG : (C₂.iCycles 1).hom ((HomologicalComplex.cyclesMap G 1).hom c) = (G.f 1).hom f := by
      change (CategoryStruct.comp (HomologicalComplex.cyclesMap G 1) (C₂.iCycles 1)).hom c =
        (CategoryStruct.comp (C₁.iCycles 1) (G.f 1)).hom c
      rw [HomologicalComplex.cyclesMap_i]
    have hto : (C₂.iCycles 1).hom ((C₂.toCycles 0 1).hom b) = (C₂.d 0 1).hom b := by
      change (CategoryStruct.comp (C₂.toCycles 0 1) (C₂.iCycles 1)).hom b = (C₂.d 0 1).hom b
      rw [HomologicalComplex.toCycles_i]
    rw [hF, hG, hto, hb]
  have hpi : (C₂.homologyπ 1).hom ((HomologicalComplex.cyclesMap F 1).hom c -
      (HomologicalComplex.cyclesMap G 1).hom c) = 0 := by
    rw [hcyc]
    change (CategoryStruct.comp (C₂.toCycles 0 1) (C₂.homologyπ 1)).hom b = 0
    rw [HomologicalComplex.toCycles_comp_homologyπ]
    rfl
  rw [map_sub, sub_eq_zero] at hpi
  exact hpi

private lemma homologyMap_nsmul_id (C : CochainComplex (TopModuleCat.{0} k) ℕ) (n : ℕ) :
    HomologicalComplex.homologyMap (n • 𝟙 C) 1 = n • 𝟙 (C.homology 1) := by
  induction n with
  | zero => simp [HomologicalComplex.homologyMap_zero]
  | succ n ih =>
    rw [succ_nsmul, HomologicalComplex.homologyMap_add, ih, HomologicalComplex.homologyMap_id,
      succ_nsmul]

end HomologyHelper

/- ### Part 2: Homogeneous 1-cochains, conjugation invariance, and corestriction -/

section ContCohom

variable {k : Type} [CommRing k] [TopologicalSpace k]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma inv_X1_apply {A : TopRep.{0} k G} (f : (homogeneousCochains A).X 1) (h g₀ g₁ : G) :
    A.ρ h (f.1 g₀ g₁) = f.1 (h * g₀) (h * g₁) := by
  have h1 := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (f.2 h) (h * g₀)) (h * g₁)
  simpa [ContRepresentation.coind₁_apply_apply] using h1

private lemma d01_apply {A : TopRep.{0} k G} (b : (homogeneousCochains A).X 0) (g₀ g₁ : G) :
    (((homogeneousCochains A).d 0 1).hom b).1 g₀ g₁ = b.1 g₁ - b.1 g₀ := by
  rw [homogeneousCochains.d_apply]
  change ((d A 1).hom b.1) g₀ g₁ = b.1 g₁ - b.1 g₀
  simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply]

private lemma cocycle1_eq {A : TopRep.{0} k G} (f : (homogeneousCochains A).X 1)
    (hf : ((homogeneousCochains A).d 1 2).hom f = 0) (a b c : G) :
    f.1 b c - f.1 a c + f.1 a b = 0 := by
  have h0 : (((homogeneousCochains A).d 1 2).hom f).1 a b c = 0 := by
    rw [hf]; rfl
  rw [homogeneousCochains.d_apply] at h0
  change ((d A 2).hom f.1) a b c = 0 at h0
  have h0' : f.1 b c - (f.1 a c - f.1 a b) = 0 := by
    simpa [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply] using h0
  abel_nf at h0' ⊢
  exact h0'

private lemma cocycle1_diff {A : TopRep.{0} k G} (f : (homogeneousCochains A).X 1)
    (hf : ((homogeneousCochains A).d 1 2).hom f = 0) (a b c d : G) :
    f.1 a b - f.1 c d = f.1 d b - f.1 c a := by
  have h1 := cocycle1_eq f hf c a b
  have h2 := cocycle1_eq f hf c d b
  have h3 : (f.1 a b - f.1 c d) - (f.1 d b - f.1 c a) =
      (f.1 a b - f.1 c b + f.1 c a) - (f.1 d b - f.1 c b + f.1 c d) := by abel
  rw [h1, h2, sub_self] at h3
  exact sub_eq_zero.mp h3

/-- Inner automorphism `g ↦ γ * g * γ⁻¹` as a continuous monoid hom. -/
private def conjHom (γ : G) : G →ₜ* G where
  toFun g := γ * g * γ⁻¹
  map_one' := by simp
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

/-- The intertwining map `res (conjHom γ) A ⟶ A` given by `A.ρ γ⁻¹`. -/
private def conjRepMap (A : TopRep.{0} k G) (γ : G) :
    res (conjHom γ : G →* G) A ⟶ A :=
  TopRep.ofHom
    { toContinuousLinearMap := A.ρ γ⁻¹
      isIntertwining' := fun g => by
        ext x
        change A.ρ γ⁻¹ (A.ρ (γ * g * γ⁻¹) x) = A.ρ g (A.ρ γ⁻¹ x)
        have h1 : A.ρ γ⁻¹ * A.ρ (γ * g * γ⁻¹) = A.ρ g * A.ρ γ⁻¹ := by
          rw [← map_mul, ← map_mul]
          congr 1
          group
        exact congrArg (fun m : A →L[k] A => m x) h1 }

private lemma map_conj_eq_id [DiscreteTopology k] (A : TopRep.{0} k G)
    (hact : ∀ m : A, Continuous (fun g : G => A.ρ g m)) (γ : G) :
    ContinuousCohomology.map (conjHom γ) (conjRepMap A γ) 1 = 𝟙 (continuousCohomology 1 A) := by
  rw [← HomologicalComplex.homologyMap_id]
  apply homologyMap_eq_of_coboundary
  intro f hf
  let bFun : C(G, A) := ⟨fun g => A.ρ g (f.1 1 γ⁻¹), hact (f.1 1 γ⁻¹)⟩
  have hb_inv : bFun ∈ (resolutionX A 1).ρ.invariants := by
    intro h
    ext g
    change A.ρ h (A.ρ (h⁻¹ * g) (f.1 1 γ⁻¹)) = A.ρ g (f.1 1 γ⁻¹)
    have hmul : A.ρ h * A.ρ (h⁻¹ * g) = A.ρ g := by
      rw [← map_mul, mul_inv_cancel_left]
    exact congrArg (fun m : A →L[k] A => m (f.1 1 γ⁻¹)) hmul
  refine ⟨⟨bFun, hb_inv⟩, ?_⟩
  apply Subtype.ext
  ext g₀ g₁
  have hRHS : (((homogeneousCochains A).d 0 1).hom ⟨bFun, hb_inv⟩).1 g₀ g₁ = bFun g₁ - bFun g₀ :=
    d01_apply ⟨bFun, hb_inv⟩ g₀ g₁
  have hLHS : (((cochainsMap (conjHom γ) (conjRepMap A γ)).f 1).hom f -
      (HomologicalComplex.Hom.f (𝟙 (homogeneousCochains A)) 1).hom f).1 g₀ g₁ =
      A.ρ γ⁻¹ (f.1 (γ * g₀ * γ⁻¹) (γ * g₁ * γ⁻¹)) - f.1 g₀ g₁ := rfl
  rw [hLHS, hRHS, inv_X1_apply]
  have h1 : γ⁻¹ * (γ * g₀ * γ⁻¹) = g₀ * γ⁻¹ := by group
  have h2 : γ⁻¹ * (γ * g₁ * γ⁻¹) = g₁ * γ⁻¹ := by group
  rw [h1, h2]
  have hb0 : bFun g₀ = f.1 g₀ (g₀ * γ⁻¹) := by
    change A.ρ g₀ (f.1 1 γ⁻¹) = f.1 g₀ (g₀ * γ⁻¹)
    rw [inv_X1_apply, mul_one]
  have hb1 : bFun g₁ = f.1 g₁ (g₁ * γ⁻¹) := by
    change A.ρ g₁ (f.1 1 γ⁻¹) = f.1 g₁ (g₁ * γ⁻¹)
    rw [inv_X1_apply, mul_one]
  rw [hb0, hb1]
  exact cocycle1_diff f hf (g₀ * γ⁻¹) (g₁ * γ⁻¹) g₀ g₁

/- Corestriction for an open subgroup of finite index -/

private def postcompCLM {X U V : Type} [TopologicalSpace X]
    [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U] [Module k U]
    [ContinuousSMul k U]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
    [ContinuousSMul k V]
    (α : U →L[k] V) : C(X, U) →L[k] C(X, V) where
  toFun F := (α : C(U, V)).comp F
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := ContinuousMap.continuous_postcomp _

private def pullCLM {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep.{0} k G} (ι : H →ₜ* G) (ψ : C(G, H)) (α : A →L[k] A) :
    (i : ℕ) → resolutionX (res (ι : H →* G) A) i →L[k] resolutionX A i
  | 0 => α
  | i + 1 => (ContinuousMap.compCLM k (resolutionX A i) ψ).comp
      (postcompCLM (pullCLM ι ψ α i))

private lemma pullCLM_zero {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep.{0} k G} (ι : H →ₜ* G) (ψ : C(G, H)) (α : A →L[k] A) (x : A) :
    pullCLM ι ψ α 0 x = α x := rfl

private lemma pullCLM_succ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep.{0} k G} (ι : H →ₜ* G) (ψ : C(G, H)) (α : A →L[k] A) (i : ℕ)
    (F : resolutionX (res (ι : H →* G) A) (i + 1)) (g : G) :
    pullCLM ι ψ α (i + 1) F g = pullCLM ι ψ α i (F (ψ g)) := rfl

private lemma pullCLM_comp_d {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep.{0} k G} (ι : H →ₜ* G) (ψ : C(G, H)) (α : A →L[k] A) (i : ℕ)
    (F : resolutionX (res (ι : H →* G) A) i) :
    (d A i).hom (pullCLM ι ψ α i F) = pullCLM ι ψ α (i + 1) ((d (res (ι : H →* G) A) i).hom F) := by
  induction i with
  | zero =>
    ext g
    rfl
  | succ i ih =>
    ext g₀ g₁
    change pullCLM ι ψ α (i + 1) F g₁ - (d A i).hom (pullCLM ι ψ α (i + 1) F g₀) g₁ =
      pullCLM ι ψ α (i + 1) (((d (res (ι : H →* G) A) (i + 1)).hom F) (ψ g₀)) g₁
    rw [pullCLM_succ, pullCLM_succ, ih]
    change pullCLM ι ψ α i (F (ψ g₁)) -
        pullCLM ι ψ α (i + 1) ((d (res (ι : H →* G) A) i).hom (F (ψ g₀))) g₁ =
      pullCLM ι ψ α i (F (ψ g₁) - (d (res (ι : H →* G) A) i).hom (F (ψ g₀)) (ψ g₁))
    rw [map_sub, pullCLM_succ]

private lemma pullCLM_rho_left {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep.{0} k G} (ι : H →ₜ* G) (ψ : C(G, H)) (α : A →L[k] A) (γ : G) (i : ℕ)
    (F : resolutionX (res (ι : H →* G) A) i) :
    (resolutionX A i).ρ γ (pullCLM ι ψ α i F) =
      pullCLM ι (ψ.comp (ContinuousMap.mulLeft γ⁻¹)) ((A.ρ γ).comp α) i F := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext g
    change (resolutionX A i).ρ γ (pullCLM ι ψ α i (F (ψ (γ⁻¹ * g)))) =
      pullCLM ι (ψ.comp (ContinuousMap.mulLeft γ⁻¹)) ((A.ρ γ).comp α) i (F (ψ (γ⁻¹ * g)))
    exact ih (F (ψ (γ⁻¹ * g)))

private lemma pullCLM_rho_right {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep.{0} k G} (ι : H →ₜ* G) (ψ : C(G, H)) (α : A →L[k] A) (h : H) (i : ℕ)
    (F : resolutionX (res (ι : H →* G) A) i) :
    pullCLM ι ((ContinuousMap.mulLeft h⁻¹).comp ψ) (α.comp (A.ρ (ι h))) i F =
      pullCLM ι ψ α i ((resolutionX (res (ι : H →* G) A) i).ρ h F) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext g
    change pullCLM ι ((ContinuousMap.mulLeft h⁻¹).comp ψ) (α.comp (A.ρ (ι h))) i (F (h⁻¹ * ψ g)) =
      pullCLM ι ψ α i ((resolutionX (res (ι : H →* G) A) i).ρ h (F (h⁻¹ * ψ g)))
    exact ih (F (h⁻¹ * ψ g))

private lemma exists_retraction_of_isOpen (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ π : C(G, H), (∀ (h : H) (g : G), π (h * g) = h * π g) ∧
      (∀ g : G, (π g : G) = g * Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H)) := by
  have hmem : ∀ g : G, g * Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H) ∈ H := by
    intro g
    have hq : (QuotientGroup.mk g⁻¹ : G ⧸ H) =
        QuotientGroup.mk (Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H)) :=
      (Quotient.out_eq _).symm
    rw [QuotientGroup.eq, inv_inv] at hq
    exact hq
  let πFun : G → H := fun g => ⟨g * Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H), hmem g⟩
  have hcont : Continuous πFun := by
    rw [continuous_iff_continuousAt]
    intro g₀
    let U : Set G := (fun g => g₀ * g⁻¹) ⁻¹' (H : Set G)
    have hUopen : IsOpen U := hH.preimage (continuous_const.mul continuous_inv)
    have hg₀U : g₀ ∈ U := by simp [U, H.one_mem]
    have hcont' : ContinuousAt
        (fun g => g * Quotient.out (QuotientGroup.mk g₀⁻¹ : G ⧸ H)) g₀ :=
      (continuous_id.mul continuous_const).continuousAt
    have heq : (fun g => (πFun g : G)) =ᶠ[nhds g₀]
        (fun g => g * Quotient.out (QuotientGroup.mk g₀⁻¹ : G ⧸ H)) := by
      filter_upwards [hUopen.mem_nhds hg₀U] with g hg
      have hq : (QuotientGroup.mk g⁻¹ : G ⧸ H) = (QuotientGroup.mk g₀⁻¹ : G ⧸ H) := by
        rw [QuotientGroup.eq, inv_inv]
        have : (g₀ * g⁻¹)⁻¹ ∈ H := H.inv_mem hg
        simpa [mul_inv_rev] using this
      simp [πFun, hq]
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hcont'.congr heq.symm)
  refine ⟨⟨πFun, hcont⟩, ?_, fun g => rfl⟩
  intro h g
  ext
  change (h : G) * g * Quotient.out (QuotientGroup.mk ((h : G) * g)⁻¹ : G ⧸ H) =
    (h : G) * (g * Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H))
  have hq : (QuotientGroup.mk ((h : G) * g)⁻¹ : G ⧸ H) = (QuotientGroup.mk g⁻¹ : G ⧸ H) := by
    rw [mul_inv_rev, QuotientGroup.eq]
    simp [mul_assoc, h.2]
  rw [hq, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma quotientGroup_mk_mul_out (H : Subgroup G) (γ : G) (q : G ⧸ H) :
    (QuotientGroup.mk (γ * q.out) : G ⧸ H) = QuotientGroup.mk (γ • q).out := by
  calc (QuotientGroup.mk (γ * q.out) : G ⧸ H)
      = γ • (QuotientGroup.mk q.out : G ⧸ H) := rfl
    _ = γ • q := by rw [QuotientGroup.out_eq']
    _ = QuotientGroup.mk (γ • q).out := (QuotientGroup.out_eq' (γ • q)).symm

private lemma cor_res_kills_kernel [DiscreteTopology k] (A : TopRep.{0} k G)
    (hact : ∀ m : A, Continuous (fun g : G => A.ρ g m))
    (H : Subgroup G) (hHopen : IsOpen (H : Set G)) [H.FiniteIndex] :
    let ι : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩
    ∀ x : continuousCohomology 1 A,
      (ContinuousCohomology.map ι (𝟙 (res (ι : H →* G) A)) 1).hom x = 0 →
      H.index • x = 0 := by
  classical
  intro ι
  obtain ⟨π, hπ_equiv, hπ_val⟩ := exists_retraction_of_isOpen H hHopen
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let ψt (t : G) : C(G, H) := π.comp (ContinuousMap.mulLeft t⁻¹)
  have hterm_indep : ∀ (i : ℕ) (F : (homogeneousCochains (res (ι : H →* G) A)).X i)
      (t : G) (h : H),
      pullCLM (k := k) ι (ψt (t * h)) (A.ρ (t * h)) (i + 1) F.1 =
        pullCLM (k := k) ι (ψt t) (A.ρ t) (i + 1) F.1 := by
    intro i F t h
    have hψ : ψt (t * h) = (ContinuousMap.mulLeft h⁻¹).comp (ψt t) := by
      apply ContinuousMap.ext
      intro g
      change π ((t * (h : G))⁻¹ * g) = h⁻¹ * π (t⁻¹ * g)
      rw [mul_inv_rev, mul_assoc]
      exact hπ_equiv h⁻¹ (t⁻¹ * g)
    have hα : A.ρ (t * (h : G)) = (A.ρ t).comp (A.ρ (ι h)) :=
      map_mul A.ρ t (h : G)
    rw [hψ, hα, pullCLM_rho_right, F.2 h]
  have hterm_wellDef : ∀ (i : ℕ) (F : (homogeneousCochains (res (ι : H →* G) A)).X i)
      (t₁ t₂ : G), (QuotientGroup.mk t₁ : G ⧸ H) = (QuotientGroup.mk t₂ : G ⧸ H) →
      pullCLM (k := k) ι (ψt t₁) (A.ρ t₁) (i + 1) F.1 =
        pullCLM (k := k) ι (ψt t₂) (A.ρ t₂) (i + 1) F.1 := by
    intro i F t₁ t₂ hq
    rw [QuotientGroup.eq] at hq
    have ht : t₂ = t₁ * (⟨t₁⁻¹ * t₂, hq⟩ : H) := by simp
    rw [ht, hterm_indep]
  let corMapRaw (i : ℕ) :
      (homogeneousCochains (res (ι : H →* G) A)).X i →L[k] resolutionX A (i + 1) :=
    ∑ q : G ⧸ H, (pullCLM (k := k) ι (ψt q.out) (A.ρ q.out) (i + 1)).comp
      (ContinuousLinearMap.mk (Submodule.subtype _) continuous_subtype_val)
  have hcor_inv : ∀ (i : ℕ) (F : (homogeneousCochains (res (ι : H →* G) A)).X i),
      corMapRaw i F ∈ (resolutionX A (i + 1)).ρ.invariants := by
    intro i F γ
    simp only [corMapRaw, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ (fun q => ?_)
    change (resolutionX A (i + 1)).ρ γ (pullCLM (k := k) ι (ψt q.out) (A.ρ q.out) (i + 1) F.1) =
      pullCLM (k := k) ι (ψt (γ • q).out) (A.ρ (γ • q).out) (i + 1) F.1
    rw [pullCLM_rho_left]
    have hψ : (ψt q.out).comp (ContinuousMap.mulLeft γ⁻¹) = ψt (γ * q.out) := by
      apply ContinuousMap.ext
      intro g
      change π (q.out⁻¹ * (γ⁻¹ * g)) = π ((γ * q.out)⁻¹ * g)
      rw [mul_inv_rev, mul_assoc]
    have hα : (A.ρ γ).comp (A.ρ q.out) = A.ρ (γ * q.out) := (map_mul A.ρ γ q.out).symm
    rw [hψ, hα]
    exact hterm_wellDef i F (γ * q.out) (γ • q).out (quotientGroup_mk_mul_out H γ q)
  let corCochains : homogeneousCochains (res (ι : H →* G) A) ⟶ homogeneousCochains A :=
    { f := fun i => TopModuleCat.ofHom
        ((corMapRaw i).codRestrict (resolutionX A (i + 1)).ρ.invariants (hcor_inv i))
      comm' := by
        intro i j hij
        subst hij
        ext F
        apply Subtype.ext
        let σ : (homogeneousCochains A).X i := ⟨corMapRaw i F, hcor_inv i F⟩
        have hL : (((homogeneousCochains A).d i (i + 1)).hom σ).1 =
            (d A (i + 1)).hom (corMapRaw i F) :=
          homogeneousCochains.d_apply A i σ
        have hR : (((homogeneousCochains (res (ι : H →* G) A)).d i (i + 1)).hom F).1 =
            (d (res (ι : H →* G) A) (i + 1)).hom F.1 :=
          homogeneousCochains.d_apply (res (ι : H →* G) A) i F
        change (((homogeneousCochains A).d i (i + 1)).hom σ).1 =
          corMapRaw (i + 1) (((homogeneousCochains (res (ι : H →* G) A)).d i (i + 1)).hom F)
        rw [hL]
        simp only [corMapRaw, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.comp_apply, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change (d A (i + 1)).hom (pullCLM (k := k) ι (ψt q.out) (A.ρ q.out) (i + 1) F.1) =
          pullCLM (k := k) ι (ψt q.out) (A.ρ q.out) (i + 2)
            ((((homogeneousCochains (res (ι : H →* G) A)).d i (i + 1)).hom F).1)
        rw [hR]
        exact pullCLM_comp_d (k := k) ι (ψt q.out) (A.ρ q.out) (i + 1) F.1 }
  have hcomp_eq : HomologicalComplex.homologyMap
      (CategoryStruct.comp (cochainsMap ι (𝟙 (res (ι : H →* G) A))) corCochains) 1 =
      H.index • 𝟙 (continuousCohomology 1 A) := by
    rw [← homologyMap_nsmul_id]
    apply homologyMap_eq_of_coboundary
    intro f hf
    let termFun (q : G ⧸ H) : G → A :=
      fun g => A.ρ g (f.1 1 (Quotient.out (QuotientGroup.mk (q.out⁻¹ * g)⁻¹ : G ⧸ H)))
    have hterm_cont : ∀ q : G ⧸ H, Continuous (termFun q) := by
      intro q
      rw [continuous_iff_continuousAt]
      intro g₀
      let U : Set G := (fun g => (q.out⁻¹ * g₀) * (q.out⁻¹ * g)⁻¹) ⁻¹' (H : Set G)
      have hUopen : IsOpen U :=
        hHopen.preimage (continuous_const.mul ((continuous_const.mul continuous_id).inv))
      have hg₀U : g₀ ∈ U := by simp [U, H.one_mem]
      have hcont' : ContinuousAt
          (fun g => A.ρ g (f.1 1 (Quotient.out (QuotientGroup.mk (q.out⁻¹ * g₀)⁻¹ : G ⧸ H)))) g₀ :=
        (hact _).continuousAt
      have heq : termFun q =ᶠ[nhds g₀]
          (fun g => A.ρ g (f.1 1 (Quotient.out (QuotientGroup.mk (q.out⁻¹ * g₀)⁻¹ : G ⧸ H)))) := by
        filter_upwards [hUopen.mem_nhds hg₀U] with g hg
        have hq : (QuotientGroup.mk (q.out⁻¹ * g)⁻¹ : G ⧸ H) =
            (QuotientGroup.mk (q.out⁻¹ * g₀)⁻¹ : G ⧸ H) := by
          rw [QuotientGroup.eq, inv_inv]
          have : ((q.out⁻¹ * g₀) * (q.out⁻¹ * g)⁻¹)⁻¹ ∈ H := H.inv_mem hg
          simpa [mul_inv_rev] using this
        dsimp only [termFun]
        rw [hq]
      exact hcont'.congr heq.symm
    have hterm_eq : ∀ (q : G ⧸ H) (g : G),
        termFun q g = f.1 g (q.out * (π (q.out⁻¹ * g) : G)) := by
      intro q g
      change A.ρ g (f.1 1 (Quotient.out (QuotientGroup.mk (q.out⁻¹ * g)⁻¹ : G ⧸ H))) =
        f.1 g (q.out * (π (q.out⁻¹ * g) : G))
      rw [inv_X1_apply, mul_one, hπ_val, ← mul_assoc, mul_inv_cancel_left]
    let bFun : C(G, A) := ⟨fun g => ∑ q : G ⧸ H, termFun q g,
      continuous_finsetSum _ fun q _ => hterm_cont q⟩
    have hb_inv : bFun ∈ (resolutionX A 1).ρ.invariants := by
      intro γ
      ext g
      change A.ρ γ (∑ q : G ⧸ H, termFun q (γ⁻¹ * g)) = ∑ q : G ⧸ H, termFun q g
      rw [map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ (fun q => ?_)
      simp only [MulAction.toPerm_apply]
      rw [hterm_eq, hterm_eq, inv_X1_apply, mul_inv_cancel_left]
      congr 1
      have hq : (QuotientGroup.mk (γ * q.out) : G ⧸ H) = QuotientGroup.mk (γ • q).out :=
        quotientGroup_mk_mul_out H γ q
      rw [QuotientGroup.eq] at hq
      let h : H := ⟨(γ * q.out)⁻¹ * (γ • q).out, hq⟩
      have hrep : (γ • q).out = (γ * q.out) * (h : G) := by dsimp [h]; group
      have hpe : (π ((h : G)⁻¹ * ((γ * q.out)⁻¹ * g)) : G) =
          (h : G)⁻¹ * (π ((γ * q.out)⁻¹ * g) : G) :=
        congrArg Subtype.val (hπ_equiv h⁻¹ ((γ * q.out)⁻¹ * g))
      have harg : (γ • q).out⁻¹ * g = (h : G)⁻¹ * ((γ * q.out)⁻¹ * g) := by
        rw [hrep]; group
      rw [harg, hpe, hrep]
      have harg2 : (γ * q.out)⁻¹ * g = q.out⁻¹ * (γ⁻¹ * g) := by group
      rw [harg2]
      group
    refine ⟨⟨bFun, hb_inv⟩, ?_⟩
    apply Subtype.ext
    ext g₀ g₁
    have hRHS : (((homogeneousCochains A).d 0 1).hom ⟨bFun, hb_inv⟩).1 g₀ g₁ = bFun g₁ - bFun g₀ :=
      d01_apply ⟨bFun, hb_inv⟩ g₀ g₁
    have hcard : Fintype.card (G ⧸ H) = H.index := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    have hLHS : (((CategoryStruct.comp (cochainsMap ι (𝟙 (res (ι : H →* G) A))) corCochains).f 1).hom f -
        ((H.index • 𝟙 (homogeneousCochains A)).f 1).hom f).1 g₀ g₁ =
        (∑ q : G ⧸ H, f.1 (q.out * (π (q.out⁻¹ * g₀) : G)) (q.out * (π (q.out⁻¹ * g₁) : G))) -
          H.index • f.1 g₀ g₁ := by
      have h1 : (((CategoryStruct.comp (cochainsMap ι (𝟙 (res (ι : H →* G) A))) corCochains).f 1).hom f).1 g₀ g₁ =
          ∑ q : G ⧸ H, A.ρ q.out (f.1 (π (q.out⁻¹ * g₀) : G) (π (q.out⁻¹ * g₁) : G)) := by
        change (corMapRaw 1 (((cochainsMap ι (𝟙 (res (ι : H →* G) A))).f 1).hom f)) g₀ g₁ = _
        simp only [corMapRaw, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousMap.coe_sum]
        rfl
      have h2 : (((H.index • 𝟙 (homogeneousCochains A)).f 1).hom f).1 g₀ g₁ = H.index • f.1 g₀ g₁ :=
        rfl
      change (((CategoryStruct.comp (cochainsMap ι (𝟙 (res (ι : H →* G) A))) corCochains).f 1).hom f).1 g₀ g₁ -
        (((H.index • 𝟙 (homogeneousCochains A)).f 1).hom f).1 g₀ g₁ = _
      rw [h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inv_X1_apply]
    rw [hLHS, hRHS, ← hcard]
    have hsum_const : (Fintype.card (G ⧸ H)) • f.1 g₀ g₁ = ∑ _q : G ⧸ H, f.1 g₀ g₁ := by
      simp
    rw [hsum_const, ← Finset.sum_sub_distrib]
    change ∑ q : G ⧸ H, (f.1 (q.out * (π (q.out⁻¹ * g₀) : G)) (q.out * (π (q.out⁻¹ * g₁) : G)) -
        f.1 g₀ g₁) = (∑ q : G ⧸ H, termFun q g₁) - (∑ q : G ⧸ H, termFun q g₀)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hterm_eq, hterm_eq]
    exact cocycle1_diff f hf (q.out * (π (q.out⁻¹ * g₀) : G)) (q.out * (π (q.out⁻¹ * g₁) : G)) g₀ g₁
  intro x hx
  have h1 := congrArg (fun m => m.hom x)
    ((HomologicalComplex.homologyMap_comp (cochainsMap ι (𝟙 (res (ι : H →* G) A))) corCochains 1).symm.trans hcomp_eq)
  change (HomologicalComplex.homologyMap corCochains 1).hom
    ((ContinuousCohomology.map ι (𝟙 (res (ι : H →* G) A)) 1).hom x) = H.index • x at h1
  rw [hx, map_zero] at h1
  exact h1.symm

end ContCohom

/- ### Part 3: Algebraic closure isomorphism, Galois group embedding, and orbit continuity -/

section GaloisHelpers

private lemma galoisRepresentation_continuous_orbit {K : Type} [Field K]
    (E : WeierstrassCurve.Affine K) (P : E.galoisRepresentation) :
    Continuous (fun g : Field.absoluteGaloisGroup K => E.galoisRepresentation.ρ g P) := by
  classical
  have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro Q
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  cases P with
  | zero =>
    have hsub : Set.univ ⊆ (fun g : Field.absoluteGaloisGroup K =>
        E.galoisRepresentation.ρ g (0 : E.galoisRepresentation)) ⁻¹' {Q} := by
      intro τ _
      change E.galoisRepresentation.ρ τ 0 = Q
      have h0 : E.galoisRepresentation.ρ σ 0 = Q := hσ
      simpa using h0
    exact Filter.mem_of_superset Filter.univ_mem hsub
  | some x y hxy =>
    let Kx : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K ({x, y} : Set _)
    have hfin : FiniteDimensional K Kx :=
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        ((AlgebraicClosure.isAlgebraic K).isAlgebraic z).isIntegral
    have hopen : IsOpen (Kx.fixingSubgroup : Set Gal(AlgebraicClosure K/K)) :=
      IntermediateField.fixingSubgroup_isOpen Kx
    let U : Set (Field.absoluteGaloisGroup K) :=
      (fun τ => σ⁻¹ * τ) ⁻¹' (Kx.fixingSubgroup : Set Gal(AlgebraicClosure K/K))
    have hUopen : IsOpen U := hopen.preimage (continuous_const.mul continuous_id)
    have hσU : σ ∈ U := by
      change (σ⁻¹ * σ : Gal(AlgebraicClosure K/K)) ∈ Kx.fixingSubgroup
      rw [inv_mul_cancel]
      exact Kx.fixingSubgroup.one_mem
    refine Filter.mem_of_superset (hUopen.mem_nhds hσU) ?_
    intro τ hτ
    change E.galoisRepresentation.ρ τ (WeierstrassCurve.Affine.Point.some x y hxy) = Q
    have hfix : ∀ z ∈ Kx, (σ⁻¹ * τ).toAlgHom z = z :=
      (IntermediateField.mem_fixingSubgroup_iff Kx (σ⁻¹ * τ : Gal(AlgebraicClosure K/K))).mp hτ
    have hx : τ.toAlgHom x = σ.toAlgHom x := by
      have h1 := congrArg σ.toAlgHom (hfix x (IntermediateField.subset_adjoin K _ (by simp)))
      change (σ * (σ⁻¹ * τ)).toAlgHom x = σ.toAlgHom x at h1
      rwa [mul_inv_cancel_left] at h1
    have hy : τ.toAlgHom y = σ.toAlgHom y := by
      have h1 := congrArg σ.toAlgHom (hfix y (IntermediateField.subset_adjoin K _ (by simp)))
      change (σ * (σ⁻¹ * τ)).toAlgHom y = σ.toAlgHom y at h1
      rwa [mul_inv_cancel_left] at h1
    rw [← hσ]
    change WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom (.some x y hxy) =
      WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (.some x y hxy)
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
    congr 1

private lemma exists_galois_conj_of_embeddings {K F : Type} [Field K] [Field F]
    (ι₁ ι₂ : AlgebraicClosure K →+* F)
    (hcomm : ι₁.comp (algebraMap K (AlgebraicClosure K)) =
      ι₂.comp (algebraMap K (AlgebraicClosure K))) :
    ∃ γ : Field.absoluteGaloisGroup K, ι₂ = ι₁.comp γ.toRingHom := by
  have hrange : ∀ (j₁ j₂ : AlgebraicClosure K →+* F),
      j₁.comp (algebraMap K (AlgebraicClosure K)) =
        j₂.comp (algebraMap K (AlgebraicClosure K)) →
      ∀ a : AlgebraicClosure K, ∃ b : AlgebraicClosure K, j₁ b = j₂ a := by
    intro j₁ j₂ hj a
    have ha_int : IsIntegral K a := ((AlgebraicClosure.isAlgebraic K).isAlgebraic a).isIntegral
    let p : Polynomial K := minpoly K a
    have hp_ne : p ≠ 0 := minpoly.ne_zero ha_int
    have hsplit : (p.map (algebraMap K (AlgebraicClosure K))).Splits :=
      IsAlgClosed.splits _
    have hp_eq : p.map (algebraMap K (AlgebraicClosure K)) =
        Polynomial.C (p.map (algebraMap K (AlgebraicClosure K))).leadingCoeff *
          ((p.map (algebraMap K (AlgebraicClosure K))).roots.map
            (fun r => Polynomial.X - Polynomial.C r)).prod :=
      Polynomial.Splits.eq_prod_roots hsplit
    have hmap := congrArg (Polynomial.map j₁) hp_eq
    rw [Polynomial.map_map, hj, ← Polynomial.map_map] at hmap
    have heval := congrArg (Polynomial.eval (j₂ a)) hmap
    have hzero : Polynomial.eval (j₂ a) ((p.map (algebraMap K (AlgebraicClosure K))).map j₂) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_map, ← Polynomial.hom_eval₂,
        ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    rw [hzero, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
      Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod] at heval
    have hlc : j₁ (p.map (algebraMap K (AlgebraicClosure K))).leadingCoeff ≠ 0 := by
      rw [map_ne_zero_iff j₁ j₁.injective, Polynomial.leadingCoeff_ne_zero]
      exact Polynomial.map_ne_zero hp_ne
    have hprod0 : (((p.map (algebraMap K (AlgebraicClosure K))).roots.map
        (fun r => Polynomial.X - Polynomial.C r)).map (Polynomial.map j₁) |>.map
        (Polynomial.eval (j₂ a))).prod = 0 :=
      (mul_eq_zero.mp heval.symm).resolve_left hlc
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    obtain ⟨q, hq, hqy⟩ := hprod0
    rw [Multiset.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    rw [Multiset.mem_map] at hq'
    obtain ⟨r, _, rfl⟩ := hq'
    refine ⟨r, ?_⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hqy
    exact hqy.symm
  have h1 := hrange ι₁ ι₂ hcomm
  have h2 := hrange ι₂ ι₁ hcomm.symm
  let γFun : AlgebraicClosure K → AlgebraicClosure K := fun a => (h1 a).choose
  have hγ_spec : ∀ a, ι₁ (γFun a) = ι₂ a := fun a => (h1 a).choose_spec
  let γHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
    { toFun := γFun
      map_one' := ι₁.injective (by rw [hγ_spec, map_one, map_one])
      map_mul' := fun x y => ι₁.injective (by rw [hγ_spec, map_mul, map_mul, hγ_spec, hγ_spec])
      map_zero' := ι₁.injective (by rw [hγ_spec, map_zero, map_zero])
      map_add' := fun x y => ι₁.injective (by rw [hγ_spec, map_add, map_add, hγ_spec, hγ_spec])
      commutes' := fun q => ι₁.injective (by
        rw [hγ_spec]
        exact (RingHom.ext_iff.mp hcomm q).symm) }
  have hγ_surj : Function.Surjective γHom := by
    intro b
    obtain ⟨a, ha⟩ := h2 b
    exact ⟨a, ι₁.injective (by rw [show γHom a = γFun a from rfl, hγ_spec, ha])⟩
  refine ⟨AlgEquiv.ofBijective γHom ⟨γHom.injective, hγ_surj⟩, ?_⟩
  ext a
  exact (hγ_spec a).symm

private lemma absoluteGaloisGroup_map_exists_embedding {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (f : K₁ →+* K₂) :
    ∃ ι : AlgebraicClosure K₁ →+* AlgebraicClosure K₂,
      ι.comp (algebraMap K₁ (AlgebraicClosure K₁)) =
        (algebraMap K₂ (AlgebraicClosure K₂)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup K₂) (x : AlgebraicClosure K₁),
        ι ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (ι x) := by
  let _ : Algebra K₁ K₂ := f.toAlgebra
  let g : AlgebraicClosure K₁ →ₐ[K₁] AlgebraicClosure K₂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K₁) (AlgebraicClosure K₂) := g.toAlgebra
  refine ⟨g.toRingHom, ?_, ?_⟩
  · ext x
    exact g.commutes x
  · intro σ x
    exact (σ.restrictScalarsHom K₁).restrictNormal_commutes (AlgebraicClosure K₁) x

end GaloisHelpers

/- ### Part 4: Local completions (infinite and finite places over `ℚ`) -/

private lemma exists_infinitePlace_completion_hom (L : Type) [Field L] [Algebra ℚ L]
    (w : InfinitePlace L) :
    ∃ (v : InfinitePlace ℚ) (j : v.Completion →+* w.Completion),
      (algebraMap L w.Completion).comp (algebraMap ℚ L) =
        j.comp (algebraMap ℚ v.Completion) := by
  let v : InfinitePlace ℚ := w.comap (algebraMap ℚ L)
  have : w.LiesOver v := ⟨rfl⟩
  open scoped NumberField.LiesOver in
  refine ⟨v, NumberField.LiesOver.completionMap (v := v) (w := w), ?_⟩
  apply RingHom.ext
  intro x
  have h := IsScalarTower.algebraMap_apply ℚ v.Completion w.Completion x
  have h' := IsScalarTower.algebraMap_apply ℚ L w.Completion x
  simp only [RingHom.comp_apply]
  change algebraMap L w.Completion (algebraMap ℚ L x) =
    algebraMap v.Completion w.Completion (algebraMap ℚ v.Completion x)
  exact h'.symm.trans h

private lemma exists_finitePlace_completion_hom (L : Type) [Field L] [NumberField L] [Algebra ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (j : v.adicCompletion ℚ →+* w.adicCompletion L),
      (algebraMap L (w.adicCompletion L)).comp (algebraMap ℚ L) =
        j.comp (algebraMap ℚ (v.adicCompletion ℚ)) := by
  let fO : 𝓞 ℚ →+* 𝓞 L := algebraMap (𝓞 ℚ) (𝓞 L)
  have hne_bot : Ideal.comap fO w.asIdeal ≠ ⊥ := by
    have : Algebra.IsIntegral (𝓞 ℚ) (𝓞 L) := inferInstance
    have hne : w.asIdeal ≠ ⊥ := w.ne_bot
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hint : IsIntegral (𝓞 ℚ) x := Algebra.IsIntegral.isIntegral x
    exact Ideal.comap_ne_bot_of_algebraic_mem hx_ne hx_mem hint.isAlgebraic
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    { asIdeal := Ideal.comap fO w.asIdeal
      isPrime := w.isPrime.comap fO
      ne_bot := hne_bot }
  have hval_le : ∀ (n : ℕ) (x : ℚ),
      v.valuation ℚ x ≤ WithZero.exp (-(n : ℤ)) →
      w.valuation L (algebraMap ℚ L x) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n x hx
    let a : 𝓞 ℚ := (x.num : 𝓞 ℚ)
    let b : 𝓞 ℚ := (x.den : 𝓞 ℚ)
    have hb_ne : b ≠ 0 := by
      intro hb0
      have : (x.den : ℚ) = 0 := by
        have := congrArg (algebraMap (𝓞 ℚ) ℚ) hb0
        simp [b] at this
      exact x.den_ne_zero (Nat.cast_eq_zero.mp this)
    have hcop : IsCoprime a b := by
      simpa [a, b] using x.isCoprime_num_den.map (Int.castRingHom (𝓞 ℚ))
    have hnotmem : b ∈ v.asIdeal → a ∉ v.asIdeal := by
      intro hb ha
      obtain ⟨u, v', huv⟩ := hcop
      have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← huv]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left u ha) (v.asIdeal.mul_mem_left v' hb)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hx_div : x = algebraMap (𝓞 ℚ) ℚ a / algebraMap (𝓞 ℚ) ℚ b := by
      have haQ : algebraMap (𝓞 ℚ) ℚ a = (x.num : ℚ) := by simp [a]
      have hbQ : algebraMap (𝓞 ℚ) ℚ b = (x.den : ℚ) := by simp [b]
      rw [haQ, hbQ, x.num_div_den]
    have hx_le_one : v.valuation ℚ x ≤ 1 :=
      hx.trans (by
        rw [← WithZero.exp_zero]
        exact WithZero.exp_le_exp.mpr (by omega))
    have hb_not_v : b ∉ v.asIdeal :=
      (v.valuation_div_le_one_iff ℚ a hb_ne hnotmem).mp (hx_div ▸ hx_le_one)
    have hvb : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ b) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr hb_not_v
    have hva : v.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
      rw [← v.valuation_of_algebraMap (K := ℚ)]
      have : v.valuation ℚ x = v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ a) := by
        rw [hx_div, map_div₀, hvb, div_one]
      exact this ▸ hx
    have ha_mem : a ∈ v.asIdeal ^ n := (v.intValuation_le_pow_iff_mem a n).mp hva
    have hfa_mem : fO a ∈ w.asIdeal ^ n := by
      have hsub : Ideal.map fO (v.asIdeal ^ n) ≤ w.asIdeal ^ n := by
        rw [Ideal.map_pow]
        exact pow_le_pow_left' (Ideal.map_comap_le) n
      exact hsub (Ideal.mem_map_of_mem fO ha_mem)
    have hwa : w.intValuation (fO a) ≤ WithZero.exp (-(n : ℤ)) :=
      (w.intValuation_le_pow_iff_mem (fO a) n).mpr hfa_mem
    have hfb_not_w : fO b ∉ w.asIdeal := hb_not_v
    have hwb : w.valuation L (algebraMap (𝓞 L) L (fO b)) = 1 :=
      w.valuation_eq_one_iff_notMem.mpr hfb_not_w
    have hax : algebraMap ℚ L x =
        algebraMap (𝓞 L) L (fO a) / algebraMap (𝓞 L) L (fO b) := by
      rw [hx_div, map_div₀]
      have h1 : algebraMap ℚ L (algebraMap (𝓞 ℚ) ℚ a) = algebraMap (𝓞 L) L (fO a) :=
        (IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ L a).symm.trans
          (IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 L) L a)
      have h2 : algebraMap ℚ L (algebraMap (𝓞 ℚ) ℚ b) = algebraMap (𝓞 L) L (fO b) :=
        (IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ L b).symm.trans
          (IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 L) L b)
      rw [h1, h2]
    rw [hax, map_div₀, hwb, div_one, w.valuation_of_algebraMap]
    exact hwa
  let φVal : WithVal (v.valuation ℚ) →+* WithVal (w.valuation L) :=
    (WithVal.equiv (w.valuation L)).symm.toRingHom.comp
      ((algebraMap ℚ L).comp (WithVal.equiv (v.valuation ℚ)).toRingHom)
  have hcont : Continuous φVal := by
    apply continuous_of_continuousAt_zero φVal.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero (WithVal (v.valuation ℚ)) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal (w.valuation L)) (WithZero (Multiplicative ℤ)))]
    intro γ _
    obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer' ℚ
    let g0 : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hg0_ne : g0 ≠ 0 := by
      intro h0
      exact γ.ne_zero
        ((map_eq_zero_iff _ (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono).injective).mp h0)
    let n : ℕ := (-(WithZero.log g0)).toNat + 1
    let ϖn : WithVal (v.valuation ℚ) :=
      (WithVal.equiv (v.valuation ℚ)).symm ((algebraMap (𝓞 ℚ) ℚ ϖ) ^ n)
    have hϖn_val : (Valued.v (R := WithVal (v.valuation ℚ)) ϖn : WithZero (Multiplicative ℤ)) =
        WithZero.exp (-(n : ℤ)) := by
      change v.valuation ℚ ((algebraMap (𝓞 ℚ) ℚ ϖ) ^ n) = WithZero.exp (-(n : ℤ))
      rw [map_pow, hϖ, ← WithZero.exp_nsmul]
      simp
    have hδ_ne : (Valued.v (R := WithVal (v.valuation ℚ))).restrict ϖn ≠ 0 := by
      intro h0
      have h1 : Valued.v (R := WithVal (v.valuation ℚ)) ϖn = 0 := by
        simpa using congrArg (MonoidWithZeroHom.ValueGroup₀.embedding) h0
      rw [hϖn_val] at h1
      exact WithZero.exp_ne_zero h1
    refine ⟨Units.mk0 ((Valued.v (R := WithVal (v.valuation ℚ))).restrict ϖn) hδ_ne, trivial, ?_⟩
    intro x hx
    change (Valued.v (R := WithVal (v.valuation ℚ))).restrict x <
      (Valued.v (R := WithVal (v.valuation ℚ))).restrict ϖn at hx
    rw [Valuation.restrict_lt_iff, hϖn_val] at hx
    have hxv : v.valuation ℚ (WithVal.equiv (v.valuation ℚ) x) ≤ WithZero.exp (-(n : ℤ)) :=
      le_of_lt hx
    have hxw := hval_le n (WithVal.equiv (v.valuation ℚ) x) hxv
    have hlt : WithZero.exp (-(n : ℤ)) < g0 := by
      rw [← WithZero.exp_log hg0_ne, WithZero.exp_lt_exp]
      omega
    change (Valued.v (R := WithVal (w.valuation L))).restrict (φVal x) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt hxw hlt
  let jComp : (v.valuation ℚ).Completion →+* (w.valuation L).Completion :=
    UniformSpace.Completion.mapRingHom φVal hcont
  let j : v.adicCompletion ℚ →+* w.adicCompletion L :=
    (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
      (jComp.comp (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
  refine ⟨v, j, ?_⟩
  apply RingHom.ext
  intro x
  apply HeightOneSpectrum.adicCompletion.ext
  simp only [RingHom.comp_apply, HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, j,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, HeightOneSpectrum.adicCompletion.equiv,
    HeightOneSpectrum.adicCompletion.toCompletion_ofCompletion]
  exact (UniformSpace.Completion.mapRingHom_coe hcont ((WithVal.equiv (v.valuation ℚ)).symm x)).symm

/- ### Part 5: Modular assembly for any extension of number fields `L / K` -/

private lemma contCohom_map_congr {k : Type} [CommRing k] [TopologicalSpace k]
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep.{0} k G} {Y : TopRep.{0} k H}
    {φ₁ φ₂ : H →ₜ* G} (hφ : φ₁ = φ₂)
    {f₁ : res (φ₁ : H →* G) X ⟶ Y} {f₂ : res (φ₂ : H →* G) X ⟶ Y}
    (hf : ∀ x : X, f₁.hom x = f₂.hom x) (n : ℕ) :
    ContinuousCohomology.map φ₁ f₁ n = ContinuousCohomology.map φ₂ f₂ n := by
  subst hφ
  have hfeq : f₁ = f₂ := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext hf))
  rw [hfeq]

private lemma kernel_annihilated_of_iso_subgroup {k : Type} [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k]
    {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (A : TopRep.{0} k G) (B : TopRep.{0} k G')
    (hact : ∀ m : A, Continuous (fun g : G => A.ρ g m))
    (H : Subgroup G) (hH_open : IsOpen (H : Set G)) [H.FiniteIndex]
    (φ_to : G' →ₜ* H) (φ_inv : H →ₜ* G')
    (hφ_to_inv : φ_to.comp φ_inv = ContinuousMonoidHom.id H)
    (f_iso : res ((⟨H.subtype, continuous_subtype_val⟩ : H →ₜ* G).comp φ_to : G' →* G) A ≅ B)
    (x : continuousCohomology 1 A)
    (hx : (ContinuousCohomology.map
      ((⟨H.subtype, continuous_subtype_val⟩ : H →ₜ* G).comp φ_to) f_iso.hom 1).hom x = 0) :
    H.index • x = 0 := by
  let ι : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩
  let φ : G' →ₜ* G := ι.comp φ_to
  let f_hom_H : res (φ_to : G' →* H) (res (ι : H →* G) A) ⟶ B := f_iso.hom
  let f_inv_H : res (φ_inv : H →* G') B ⟶ res (ι : H →* G) A :=
    TopRep.ofHom
      { toContinuousLinearMap := f_iso.inv.hom.toContinuousLinearMap
        isIntertwining' := fun h => by
          ext P
          have h1 := f_iso.inv.hom.isIntertwining (φ_inv h) P
          have h2 : φ (φ_inv h) = ι h := by
            change ι ((φ_to.comp φ_inv) h) = ι h
            rw [hφ_to_inv]
            rfl
          change f_iso.inv.hom (B.ρ (φ_inv h) P) = A.ρ (ι h) (f_iso.inv.hom P)
          rw [← h2]
          exact h1 }
  let iso_H : continuousCohomology 1 (res (ι : H →* G) A) ⟶ continuousCohomology 1 B :=
    ContinuousCohomology.map φ_to f_hom_H 1
  let iso_H_inv : continuousCohomology 1 B ⟶ continuousCohomology 1 (res (ι : H →* G) A) :=
    ContinuousCohomology.map φ_inv f_inv_H 1
  have hR_factor : ContinuousCohomology.map φ f_iso.hom 1 =
      CategoryStruct.comp (ContinuousCohomology.map ι (𝟙 _) 1) iso_H := by
    have hc := ContinuousCohomology.map_comp ι φ_to (𝟙 (res (ι : H →* G) A)) f_hom_H 1
    exact (contCohom_map_congr rfl (fun _ => rfl) 1).trans hc
  have hiso_cancel : CategoryStruct.comp iso_H iso_H_inv = 𝟙 _ := by
    have hc := ContinuousCohomology.map_comp φ_to φ_inv f_hom_H f_inv_H 1
    refine hc.symm.trans ((contCohom_map_congr hφ_to_inv (fun P => ?_) 1).trans
      (ContinuousCohomology.map_id _ 1))
    exact congrArg (fun m => m.hom P) f_iso.hom_inv_id
  have hresH : (ContinuousCohomology.map ι (𝟙 _) 1).hom x = 0 := by
    have h0 : iso_H_inv.hom (iso_H.hom ((ContinuousCohomology.map ι (𝟙 _) 1).hom x)) = 0 := by
      have : iso_H.hom ((ContinuousCohomology.map ι (𝟙 _) 1).hom x) =
          (ContinuousCohomology.map φ f_iso.hom 1).hom x :=
        (congrArg (fun m => m.hom x) hR_factor).symm
      rw [this, hx, map_zero]
    have h1 := congrArg (fun m => m.hom ((ContinuousCohomology.map ι (𝟙 _) 1).hom x)) hiso_cancel
    exact h1.symm.trans h0
  exact cor_res_kills_kernel A hact H hH_open x hresH

section Assembly

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private lemma local_global_vanishing {k : Type} [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k]
    (A : TopRep.{0} k (Field.absoluteGaloisGroup K))
    (B : TopRep.{0} k (Field.absoluteGaloisGroup L))
    (hact : ∀ m : A, Continuous (fun g : Field.absoluteGaloisGroup K => A.ρ g m))
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
    (hφ_apply : ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      g ((φ σ).toAlgHom x) = σ.toAlgHom (g x))
    (f_hom : res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A ⟶ B)
    {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (i₁ : K →+* K₁) (i₂ : L →+* K₂) (j₂ : K₁ →+* K₂)
    (hsq : i₂.comp (algebraMap K L) = j₂.comp i₁)
    (x : continuousCohomology 1 A)
    (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map i₁) (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map i₂) (𝟙 _) 1).hom
      ((ContinuousCohomology.map φ f_hom 1).hom x) = 0 := by
  let ψ₁ := Field.absoluteGaloisGroup.map i₁
  let ψ₂ := Field.absoluteGaloisGroup.map i₂
  let η := Field.absoluteGaloisGroup.map j₂
  let f_res : res (φ.comp ψ₂ : _ →* _) A ⟶ res (ψ₂ : _ →* _) B :=
    TopRep.ofHom
      { toContinuousLinearMap := f_hom.hom.toContinuousLinearMap
        isIntertwining' := fun σ => f_hom.hom.isIntertwining' (ψ₂ σ) }
  have hcomp1 : CategoryStruct.comp (ContinuousCohomology.map φ f_hom 1)
      (ContinuousCohomology.map ψ₂ (𝟙 _) 1) =
      CategoryStruct.comp (ContinuousCohomology.map (φ.comp ψ₂) (𝟙 _) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) f_res 1) := by
    have hA := ContinuousCohomology.map_comp φ ψ₂ f_hom (𝟙 _) 1
    have hB := ContinuousCohomology.map_comp (φ.comp ψ₂)
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K₂)) (𝟙 _) f_res 1
    exact hA.symm.trans ((contCohom_map_congr (by ext; rfl) (fun _ => rfl) 1).trans hB)
  have h1 : (ContinuousCohomology.map ψ₂ (𝟙 _) 1).hom
      ((ContinuousCohomology.map φ f_hom 1).hom x) =
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) f_res 1).hom
        ((ContinuousCohomology.map (φ.comp ψ₂) (𝟙 _) 1).hom x) :=
    congrArg (fun m => m.hom x) hcomp1
  rw [h1]
  suffices htarget : (ContinuousCohomology.map (φ.comp ψ₂) (𝟙 _) 1).hom x = 0 by
    simp [htarget]
  have h2 : (ContinuousCohomology.map (ψ₁.comp η) (𝟙 _) 1).hom x = 0 := by
    have hc := ContinuousCohomology.map_comp (X := A) (Y := res (ψ₁ : _ →* _) A)
      (Z := res (ψ₁.comp η : _ →* _) A) ψ₁ η (𝟙 _) (𝟙 _) 1
    have hc' : ContinuousCohomology.map (ψ₁.comp η) (𝟙 _) 1 =
        CategoryStruct.comp (ContinuousCohomology.map ψ₁ (𝟙 _) 1)
          (ContinuousCohomology.map η (𝟙 _) 1) :=
      (contCohom_map_congr rfl (fun _ => rfl) 1).trans hc
    rw [congrArg (fun m => m.hom x) hc']
    change (ContinuousCohomology.map η (𝟙 _) 1).hom
      ((ContinuousCohomology.map ψ₁ (𝟙 _) 1).hom x) = 0
    rw [hx, map_zero]
  obtain ⟨ι_i₁, hi₁_comm, hi₁_gal⟩ := absoluteGaloisGroup_map_exists_embedding i₁
  obtain ⟨ι_i₂, hi₂_comm, hi₂_gal⟩ := absoluteGaloisGroup_map_exists_embedding i₂
  obtain ⟨ι_j₂, hj₂_comm, hj₂_gal⟩ := absoluteGaloisGroup_map_exists_embedding j₂
  let emb₁ : AlgebraicClosure K →+* AlgebraicClosure K₂ := ι_i₂.comp g.toRingHom
  let emb₂ : AlgebraicClosure K →+* AlgebraicClosure K₂ := ι_j₂.comp ι_i₁
  have hemb_comm : emb₁.comp (algebraMap K (AlgebraicClosure K)) =
      emb₂.comp (algebraMap K (AlgebraicClosure K)) := by
    apply RingHom.ext
    intro q
    change ι_i₂ (g (algebraMap K (AlgebraicClosure K) q)) =
      ι_j₂ (ι_i₁ (algebraMap K (AlgebraicClosure K) q))
    rw [g.commutes q, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) q]
    have h1' := RingHom.ext_iff.mp hi₂_comm (algebraMap K L q)
    have h2' := RingHom.ext_iff.mp hi₁_comm q
    have h3' := RingHom.ext_iff.mp hj₂_comm (i₁ q)
    have h4' := RingHom.ext_iff.mp hsq q
    simp only [RingHom.comp_apply] at h1' h2' h3' h4'
    rw [h1', h2', h3', h4']
  obtain ⟨γ, hγ⟩ := exists_galois_conj_of_embeddings emb₁ emb₂ hemb_comm
  have hconj : φ.comp ψ₂ = (conjHom γ).comp (ψ₁.comp η) := by
    apply ContinuousMonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro z
    apply emb₁.injective
    have hL : emb₁ (((φ.comp ψ₂) σ).toAlgHom z) = σ.toAlgHom (emb₁ z) := by
      change ι_i₂ (g ((φ (ψ₂ σ)).toAlgHom z)) = σ.toAlgHom (ι_i₂ (g z))
      rw [hφ_apply, hi₂_gal]
    have hR : emb₁ ((((conjHom γ).comp (ψ₁.comp η)) σ).toAlgHom z) = σ.toAlgHom (emb₁ z) := by
      change emb₁ (γ.toAlgHom ((ψ₁ (η σ)).toAlgHom (γ.symm.toAlgHom z))) = σ.toAlgHom (emb₁ z)
      have hγ_app : ∀ u, emb₁ (γ.toAlgHom u) = emb₂ u := fun u => (RingHom.ext_iff.mp hγ u).symm
      rw [hγ_app]
      change ι_j₂ (ι_i₁ ((ψ₁ (η σ)).toAlgHom (γ.symm.toAlgHom z))) = σ.toAlgHom (emb₁ z)
      rw [hi₁_gal, hj₂_gal]
      change σ.toAlgHom (emb₂ (γ.symm.toAlgHom z)) = σ.toAlgHom (emb₁ z)
      rw [← hγ_app]
      exact congrArg (fun u => σ.toAlgHom (emb₁ u)) (γ.apply_symm_apply z)
    exact hL.trans hR.symm
  let conjCoef : res (φ.comp ψ₂ : _ →* _) A ⟶ res (ψ₁.comp η : _ →* _) A :=
    TopRep.ofHom
      { toContinuousLinearMap := A.ρ γ⁻¹
        isIntertwining' := fun σ => by
          ext P
          change A.ρ γ⁻¹ (A.ρ ((φ.comp ψ₂) σ) P) = A.ρ ((ψ₁.comp η) σ) (A.ρ γ⁻¹ P)
          have hm : A.ρ γ⁻¹ * A.ρ ((φ.comp ψ₂) σ) = A.ρ ((ψ₁.comp η) σ) * A.ρ γ⁻¹ := by
            rw [hconj, ← map_mul, ← map_mul]
            congr 1
            change γ⁻¹ * (γ * (ψ₁.comp η) σ * γ⁻¹) = (ψ₁.comp η) σ * γ⁻¹
            group
          exact congrArg (fun m : A →L[k] A => m P) hm }
  have hmid' : ContinuousCohomology.map (φ.comp ψ₂) conjCoef 1 =
      ContinuousCohomology.map (ψ₁.comp η) (𝟙 _) 1 := by
    have hc := ContinuousCohomology.map_comp (conjHom γ) (ψ₁.comp η)
      (conjRepMap A γ) (𝟙 _) 1
    rw [map_conj_eq_id A hact γ, Category.id_comp] at hc
    exact (contCohom_map_congr hconj (fun _ => rfl) 1).trans hc
  let invCoef : res (ψ₁.comp η : _ →* _) A ⟶ res (φ.comp ψ₂ : _ →* _) A :=
    TopRep.ofHom
      { toContinuousLinearMap := A.ρ γ
        isIntertwining' := fun σ => by
          ext P
          change A.ρ γ (A.ρ ((ψ₁.comp η) σ) P) = A.ρ ((φ.comp ψ₂) σ) (A.ρ γ P)
          have hm : A.ρ γ * A.ρ ((ψ₁.comp η) σ) = A.ρ ((φ.comp ψ₂) σ) * A.ρ γ := by
            rw [hconj, ← map_mul, ← map_mul]
            congr 1
            change γ * (ψ₁.comp η) σ = γ * (ψ₁.comp η) σ * γ⁻¹ * γ
            group
          exact congrArg (fun m : A →L[k] A => m P) hm }
  have hfinal : ContinuousCohomology.map (φ.comp ψ₂) (𝟙 _) 1 =
      CategoryStruct.comp (ContinuousCohomology.map (ψ₁.comp η) (𝟙 _) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) invCoef 1) := by
    rw [← hmid']
    have hc := ContinuousCohomology.map_comp (φ.comp ψ₂) (ContinuousMonoidHom.id _)
      conjCoef invCoef 1
    refine (contCohom_map_congr (by ext; rfl) (fun P => ?_) 1).trans hc
    change P = A.ρ γ (A.ρ γ⁻¹ P)
    have hm : A.ρ γ * A.ρ γ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    exact (congrArg (fun m : A →L[k] A => m P) hm).symm
  rw [congrArg (fun m => m.hom x) hfinal]
  change (ContinuousCohomology.map (ContinuousMonoidHom.id _) invCoef 1).hom
    ((ContinuousCohomology.map (ψ₁.comp η) (𝟙 _) 1).hom x) = 0
  rw [h2, map_zero]

set_option maxHeartbeats 800000 in
private lemma exists_rep_iso
    (E : WeierstrassCurve.Affine K)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
    (hφ_apply : ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      g ((φ σ).toAlgHom x) = σ.toAlgHom (g x)) :
    Nonempty (res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
      E.galoisRepresentation ≅ (E.baseChange L).galoisRepresentation) := by
  classical
  have hbc : (E.baseChange L).baseChange (AlgebraicClosure L) =
      E.baseChange (AlgebraicClosure L) := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange,
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
  let ePt₁ : (E.baseChange (AlgebraicClosure K)).Point ≃+ (E.baseChange (AlgebraicClosure L)).Point :=
    AddEquiv.ofBijective (WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom)
      ⟨WeierstrassCurve.Affine.Point.map_injective _, by
        intro P
        refine ⟨WeierstrassCurve.Affine.Point.map (W' := E) g.symm.toAlgHom P, ?_⟩
        rw [WeierstrassCurve.Affine.Point.map_map]
        have : g.toAlgHom.comp g.symm.toAlgHom = AlgHom.id K (AlgebraicClosure L) := by
          ext x; exact g.apply_symm_apply x
        rw [this, WeierstrassCurve.Affine.Point.map_id']⟩
  let ePt₂ : (E.baseChange (AlgebraicClosure L)).Point ≃+
      ((E.baseChange L).baseChange (AlgebraicClosure L)).Point :=
    hbc.symm ▸ AddEquiv.refl _
  let A := E.galoisRepresentation
  let B := (E.baseChange L).galoisRepresentation
  let ee : A ≃+ B := ePt₁.trans ePt₂
  have hcomm : ∀ (σ : Field.absoluteGaloisGroup L) (P : A),
      ee (A.ρ (φ σ) P) = B.ρ σ (ee P) := by
    intro σ P
    cases P with
    | zero =>
      change ee 0 = B.ρ σ (ee 0)
      simp
    | some x y h =>
      have h1 : ∀ (W₁ W₂ : WeierstrassCurve.Affine (AlgebraicClosure L)) (heq : W₁ = W₂)
          (x' y' : AlgebraicClosure L) (h' : W₁.Nonsingular x' y'),
          (heq ▸ AddEquiv.refl W₁.Point : W₁.Point ≃+ W₂.Point) (.some x' y' h') =
            .some x' y' (heq ▸ h') := by
        rintro W₁ _ rfl x' y' h'; rfl
      have hg_ns : ((E.baseChange L).baseChange (AlgebraicClosure L)).Nonsingular (g x) (g y) := by
        rw [hbc]
        exact (E.baseChange_nonsingular g.toAlgHom.injective _ _).mpr h
      have hL : ee (A.ρ (φ σ) (.some x y h)) =
          .some (g ((φ σ).toAlgHom x)) (g ((φ σ).toAlgHom y)) (by
            rw [hbc]
            exact (E.baseChange_nonsingular g.toAlgHom.injective _ _).mpr
              ((E.baseChange_nonsingular (φ σ).toAlgHom.injective _ _).mpr h)) := by
        change ePt₂ (WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom
          (WeierstrassCurve.Affine.Point.map (W' := E) (φ σ).toAlgHom (.some x y h))) = _
        rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
        exact h1 _ _ hbc.symm _ _ _
      have hR : B.ρ σ (ee (.some x y h)) =
          .some (σ.toAlgHom (g x)) (σ.toAlgHom (g y))
            (((E.baseChange L).baseChange_nonsingular σ.toAlgHom.injective _ _).mpr hg_ns) := by
        have hs : ee (.some x y h) = .some (g x) (g y) hg_ns := by
          change ePt₂ (WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom (.some x y h)) = _
          rw [WeierstrassCurve.Affine.Point.map_some]
          exact h1 _ _ hbc.symm _ _ _
        rw [hs]
        exact WeierstrassCurve.Affine.Point.map_some (W' := E.baseChange L) σ.toAlgHom hg_ns
      rw [hL, hR]
      simp only [hφ_apply]
      rfl
  have hcomm' : ∀ (σ : Field.absoluteGaloisGroup L) (P : B),
      ee.symm (B.ρ σ P) = A.ρ (φ σ) (ee.symm P) := by
    intro σ P
    apply ee.injective
    rw [ee.apply_symm_apply, hcomm, ee.apply_symm_apply]
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  let f_hom : res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A ⟶ B :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup L))
      (X := res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) (Y := B)
      { toContinuousLinearMap := ⟨ee.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' := fun σ => ContinuousLinearMap.ext fun P => hcomm σ P }
  let f_inv : B ⟶ res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup L))
      (X := B) (Y := res (φ : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)
      { toContinuousLinearMap := ⟨ee.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' := fun σ => ContinuousLinearMap.ext fun P => hcomm' σ P }
  exact ⟨{ hom := f_hom
           inv := f_inv
           hom_inv_id := by ext x; exact ee.symm_apply_apply x
           inv_hom_id := by ext x; exact ee.apply_symm_apply x }⟩

private lemma exists_mapOfAlgEquiv (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L) :
    ∃ φ₀ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K,
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        g ((φ₀ σ).toAlgHom x) = σ.toAlgHom (g x) := by
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun q => (g.commutes q).symm)
  exact ⟨Field.absoluteGaloisGroup.mapOfAlgebra K L, fun σ x =>
    (σ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x⟩

private lemma exists_galois_subgroup [NumberField K] [NumberField L] :
    ∃ (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
      (H : Subgroup (Field.absoluteGaloisGroup K))
      (φ_to : Field.absoluteGaloisGroup L →ₜ* H)
      (φ_inv : H →ₜ* Field.absoluteGaloisGroup L),
      IsOpen (H : Set (Field.absoluteGaloisGroup K)) ∧
      H.index = Module.finrank K L ∧
      φ_to.comp φ_inv = ContinuousMonoidHom.id H ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        g ((φ_to σ : Field.absoluteGaloisGroup K).toAlgHom x) = σ.toAlgHom (g x) := by
  classical
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
    IsAlgClosure.equiv K (AlgebraicClosure K) (AlgebraicClosure L)
  obtain ⟨φ₀, hφ₀_apply⟩ := exists_mapOfAlgEquiv g
  let embL : L →ₐ[K] AlgebraicClosure K :=
    g.symm.toAlgHom.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  let M : IntermediateField K (AlgebraicClosure K) := embL.fieldRange
  have hM_equiv : L ≃ₐ[K] M := AlgEquiv.ofInjectiveField embL
  have : FiniteDimensional K M := hM_equiv.toLinearEquiv.finiteDimensional
  have hfinrank_M : Module.finrank K M = Module.finrank K L :=
    hM_equiv.toLinearEquiv.finrank_eq.symm
  let H : Subgroup (Field.absoluteGaloisGroup K) := M.fixingSubgroup
  have hH_open : IsOpen (H : Set (Field.absoluteGaloisGroup K)) :=
    IntermediateField.fixingSubgroup_isOpen M
  have hH_index : H.index = Module.finrank K L :=
    (IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := AlgebraicClosure K) M).symm.trans hfinrank_M
  have hφ_mem : ∀ σ : Field.absoluteGaloisGroup L, φ₀ σ ∈ H := by
    intro σ
    let σ' : Gal(AlgebraicClosure K/K) := φ₀ σ
    suffices σ' ∈ M.fixingSubgroup from this
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨a, rfl⟩
    apply g.injective
    change g ((φ₀ σ).toAlgHom (embL a)) = g (embL a)
    rw [hφ₀_apply]
    change σ.toAlgHom (g (g.symm (algebraMap L (AlgebraicClosure L) a))) =
      g (g.symm (algebraMap L (AlgebraicClosure L) a))
    rw [g.apply_symm_apply]
    exact σ.toAlgHom.commutes a
  let φ_to : Field.absoluteGaloisGroup L →ₜ* H :=
    { toFun := fun σ => ⟨φ₀ σ, hφ_mem σ⟩
      map_one' := Subtype.ext (map_one φ₀)
      map_mul' := fun σ τ => Subtype.ext (map_mul φ₀ σ τ)
      continuous_toFun := φ₀.continuous.subtype_mk hφ_mem }
  let φ_invFun : H → Field.absoluteGaloisGroup L := fun ⟨τ, hτ⟩ =>
    { (g.symm.trans τ).trans g with
      commutes' := fun a => by
        change g (τ.toAlgHom (g.symm (algebraMap L (AlgebraicClosure L) a))) =
          algebraMap L (AlgebraicClosure L) a
        have hfix : τ.toAlgHom (embL a) = embL a :=
          (IntermediateField.mem_fixingSubgroup_iff M (τ : Gal(AlgebraicClosure K/K))).mp hτ
            (embL a) ⟨a, rfl⟩
        change g (τ.toAlgHom (embL a)) = _
        rw [hfix]
        exact g.apply_symm_apply _ }
  have hφ_inv_one : φ_invFun 1 = 1 :=
    AlgEquiv.ext fun y => by
      change g (g.symm y) = y
      exact g.apply_symm_apply y
  have hφ_inv_mul : ∀ a b : H, φ_invFun (a * b) = φ_invFun a * φ_invFun b := by
    rintro ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
    apply AlgEquiv.ext
    intro y
    change g (τ₁.toAlgHom (τ₂.toAlgHom (g.symm y))) =
      g (τ₁.toAlgHom (g.symm (g (τ₂.toAlgHom (g.symm y)))))
    rw [g.symm_apply_apply]
  have hφ_inv_cont : Continuous φ_invFun := by
    let φ_invMon : H →* Field.absoluteGaloisGroup L :=
      { toFun := φ_invFun, map_one' := hφ_inv_one, map_mul' := hφ_inv_mul }
    change Continuous φ_invMon
    apply continuous_of_continuousAt_one φ_invMon
    rw [ContinuousAt, map_one, nhds_induced]
    let φ_invGal : H → Gal(AlgebraicClosure L/L) := fun x => φ_invMon x
    let coeGal : H → Gal(AlgebraicClosure K/K) := fun x => x.1
    have hT : Filter.Tendsto φ_invGal (Filter.comap coeGal (nhds (1 : Gal(AlgebraicClosure K/K))))
        (nhds (1 : Gal(AlgebraicClosure L/L))) := by
      rw [((galGroupBasis K (AlgebraicClosure K)).nhds_one_hasBasis.comap coeGal).tendsto_iff
        (galGroupBasis L (AlgebraicClosure L)).nhds_one_hasBasis]
      rintro _ ⟨_, ⟨F, hF : FiniteDimensional L F, rfl⟩, rfl⟩
      let embF : (F.restrictScalars K) →ₐ[K] AlgebraicClosure K :=
        g.symm.toAlgHom.comp (F.restrictScalars K).val
      let F_K : IntermediateField K (AlgebraicClosure K) := embF.fieldRange
      have hFK : FiniteDimensional K F_K := by
        have hF_K : FiniteDimensional K (F.restrictScalars K) := FiniteDimensional.trans K L F
        exact (AlgEquiv.ofInjectiveField embF).toLinearEquiv.finiteDimensional
      refine ⟨_, ⟨_, ⟨F_K, hFK, rfl⟩, rfl⟩, fun ⟨τ, hτ⟩ hτF ⟨y, hy⟩ => ?_⟩
      let τ' : Gal(AlgebraicClosure K/K) := τ
      change g (τ' (g.symm y)) = y
      have hmem : g.symm y ∈ F_K := ⟨⟨y, hy⟩, rfl⟩
      have hfix := (IntermediateField.mem_fixingSubgroup_iff F_K τ').mp hτF (g.symm y) hmem
      rw [hfix, g.apply_symm_apply]
    exact hT
  let φ_inv : H →ₜ* Field.absoluteGaloisGroup L :=
    { toFun := φ_invFun
      map_one' := hφ_inv_one
      map_mul' := hφ_inv_mul
      continuous_toFun := hφ_inv_cont }
  have hφ_to_inv : φ_to.comp φ_inv = ContinuousMonoidHom.id _ := by
    apply ContinuousMonoidHom.ext
    rintro ⟨τ, hτ⟩
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply g.injective
    change g ((φ₀ (φ_inv ⟨τ, hτ⟩)).toAlgHom x) = g (τ.toAlgHom x)
    rw [hφ₀_apply]
    change g (τ.toAlgHom (g.symm (g x))) = g (τ.toAlgHom x)
    rw [g.symm_apply_apply]
  exact ⟨g, H, φ_to, φ_inv, hH_open, hH_index, hφ_to_inv, hφ₀_apply⟩

private lemma exists_restriction_of_numberField_general [NumberField K] [NumberField L]
    (E : WeierstrassCurve.Affine K)
    (hinf : ∀ w : InfinitePlace L, ∃ (v : InfinitePlace K) (j : v.Completion →+* w.Completion),
      (algebraMap L w.Completion).comp (algebraMap K L) = j.comp (algebraMap K v.Completion))
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L),
      ∃ (v : HeightOneSpectrum (𝓞 K)) (j : v.adicCompletion K →+* w.adicCompletion L),
        (algebraMap L (w.adicCompletion L)).comp (algebraMap K L) =
          j.comp (algebraMap K (v.adicCompletion K))) :
    ∃ r : E.tateShafarevich →+ (E.baseChange L).tateShafarevich,
      ∀ x, r x = 0 → Module.finrank K L • x = 0 := by
  classical
  obtain ⟨g, H, φ_to, φ_inv, hH_open, hH_index, hφ_to_inv, hφ_apply⟩ :=
    exists_galois_subgroup (K := K) (L := L)
  have : H.FiniteIndex := ⟨by rw [hH_index]; exact Module.finrank_pos.ne'⟩
  let ι : H →ₜ* Field.absoluteGaloisGroup K := ⟨H.subtype, continuous_subtype_val⟩
  let φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K := ι.comp φ_to
  obtain ⟨f_iso⟩ := exists_rep_iso E g φ hφ_apply
  let R_glob : continuousCohomology 1 E.galoisRepresentation ⟶
      continuousCohomology 1 (E.baseChange L).galoisRepresentation :=
    ContinuousCohomology.map φ f_iso.hom 1
  let r : E.tateShafarevich →+ (E.baseChange L).tateShafarevich :=
    (R_glob.hom.toAddMonoidHom.comp E.tateShafarevich.subtype).codRestrict _ fun x => by
      refine ⟨?_, ?_⟩
      · exact (mem_tateShafarevich _ _ _ _).mpr fun w => by
          obtain ⟨v, j, hsq⟩ := hinf w
          exact local_global_vanishing E.galoisRepresentation (E.baseChange L).galoisRepresentation
            (galoisRepresentation_continuous_orbit E) g φ hφ_apply f_iso.hom
            (algebraMap K v.Completion) (algebraMap L w.Completion) j hsq x.val
            ((mem_tateShafarevich _ _ _ _).mp x.property.1 v)
      · exact (mem_tateShafarevich _ _ _ _).mpr fun w => by
          obtain ⟨v, j, hsq⟩ := hfin w
          exact local_global_vanishing E.galoisRepresentation (E.baseChange L).galoisRepresentation
            (galoisRepresentation_continuous_orbit E) g φ hφ_apply f_iso.hom
            (algebraMap K (v.adicCompletion K)) (algebraMap L (w.adicCompletion L)) j hsq x.val
            ((mem_tateShafarevich _ _ _ _).mp x.property.2 v)
  refine ⟨r, fun x hx => ?_⟩
  apply Subtype.ext
  have hx_glob : R_glob.hom x.val = 0 := congrArg Subtype.val hx
  have hkill := kernel_annihilated_of_iso_subgroup E.galoisRepresentation
    (E.baseChange L).galoisRepresentation (galoisRepresentation_continuous_orbit E)
    H hH_open φ_to φ_inv hφ_to_inv f_iso x.val hx_glob
  rw [← hH_index]
  exact hkill

end Assembly

end OMA.WeakBSDRestriction

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1.H1 := by
  intro E _ L _ _ _ _
  exact OMA.WeakBSDRestriction.exists_restriction_of_numberField_general E
    (OMA.WeakBSDRestriction.exists_infinitePlace_completion_hom L)
    (OMA.WeakBSDRestriction.exists_finitePlace_completion_hom L)
