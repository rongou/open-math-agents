import OMAStatements.S_mo_144260
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_144260

open LieModule.Cohomology

/-! ### Part 1: Triviality of the L-action on its center Z -/

private lemma mem_center_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) : x ∈ LieAlgebra.center R L ↔ ∀ y : L, ⁅y, x⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule R L L x

private lemma lie_quot_mk_surjective {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (N : LieSubmodule R L M) : Function.Surjective (LieSubmodule.Quotient.mk' N) :=
  fun q => Quotient.inductionOn' q fun x => ⟨x, rfl⟩


private lemma center_isTrivial (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieModule.IsTrivial L (LieAlgebra.center R L) := by
  refine ⟨fun x z => ?_⟩
  ext
  exact (mem_center_iff z.1).mp z.2 x

private lemma part1_center_trivial (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieModule.IsTrivial L (LieAlgebra.center R L) ∧
    Z0 R L (LieAlgebra.center R L) = ⊤ ∧
    B1 R L (LieAlgebra.center R L) = ⊥ ∧
    ∀ (f : oneCochain R L (LieAlgebra.center R L)) (x y : L),
      d₁₂ R L (LieAlgebra.center R L) f x y = -f ⁅x, y⁆ := by
  have : LieModule.IsTrivial L (LieAlgebra.center R L) := center_isTrivial R L
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    rw [Z0, LinearMap.mem_ker]
    apply LinearMap.ext; intro x; apply Subtype.coe_injective
    exact congrArg Subtype.val (trivial_lie_zero L _ x z)
  · rw [eq_bot_iff]
    rintro f ⟨z, rfl⟩
    rw [Submodule.mem_bot]
    apply LinearMap.ext; intro x; apply Subtype.coe_injective
    exact congrArg Subtype.val (trivial_lie_zero L _ x z)
  · intro f x y
    exact d₁₂_apply_apply_ofTrivial R L (LieAlgebra.center R L) f x y

/-! ### Part 2: Degree-wise short exact sequence of cochain complexes over a field -/

private lemma exists_linear_section {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] :
    ∃ s : (L ⧸ LieAlgebra.center K L) →ₗ[K] L,
      (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)).toLinearMap ∘ₗ s = LinearMap.id := by
  let π := (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)).toLinearMap
  exact LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr (lie_quot_mk_surjective _))

private lemma cochainMap1_injective {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (hf : Function.Injective f) :
    Function.Injective (cochainMap1 f) := by
  intro a b h
  ext x
  exact hf (congrArg (fun g : oneCochain R L N => g x) h)

private lemma cochainMap2_injective {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (hf : Function.Injective f) :
    Function.Injective (cochainMap2 f) := by
  intro a b h
  ext x y
  exact hf (congrArg (fun g : twoCochain R L N => g x y) h)

private lemma cochainMap1_comp_d01 {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) :
    cochainMap1 f ∘ₗ d01 R L M = d01 R L N ∘ₗ f.toLinearMap := by
  ext m x
  exact f.map_lie x m

private lemma cochainMap2_comp_d₁₂ {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) :
    cochainMap2 f ∘ₗ d₁₂ R L M = d₁₂ R L N ∘ₗ cochainMap1 f := by
  ext g x y
  change f (⁅x, g y⁆ - ⁅y, g x⁆ - g ⁅x, y⁆) = ⁅x, f (g y)⁆ - ⁅y, f (g x)⁆ - f (g ⁅x, y⁆)
  simp only [map_sub, f.map_lie]

private lemma map_d₂₃ {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M) (x y z : L) :
    f (d₂₃ R L M a x y z) = d₂₃ R L N (cochainMap2 f a) x y z := by
  simp only [d₂₃_apply, map_sub, map_add, f.map_lie]
  rfl

private lemma part2_ses_cochains (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    let Z := LieAlgebra.center K L
    let ι : Z →ₗ⁅K,L⁆ L := LieSubmodule.incl Z
    let π : L →ₗ⁅K,L⁆ L ⧸ Z := LieSubmodule.Quotient.mk' Z
    Function.Injective ι ∧
    Function.Surjective π ∧
    LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap ∧
    Function.Injective (cochainMap1 ι) ∧
    Function.Surjective (cochainMap1 π) ∧
    LinearMap.range (cochainMap1 ι) = LinearMap.ker (cochainMap1 π) ∧
    Function.Injective (cochainMap2 ι) ∧
    Function.Surjective (cochainMap2 π) ∧
    LinearMap.range (cochainMap2 ι) = LinearMap.ker (cochainMap2 π) ∧
    cochainMap1 ι ∘ₗ d01 K L Z = d01 K L L ∘ₗ ι.toLinearMap ∧
    cochainMap1 π ∘ₗ d01 K L L = d01 K L (L ⧸ Z) ∘ₗ π.toLinearMap ∧
    cochainMap2 ι ∘ₗ d₁₂ K L Z = d₁₂ K L L ∘ₗ cochainMap1 ι ∧
    cochainMap2 π ∘ₗ d₁₂ K L L = d₁₂ K L (L ⧸ Z) ∘ₗ cochainMap1 π ∧
    (∀ (a : twoCochain K L Z) (x y z : L),
      ι (d₂₃ K L Z a x y z) = d₂₃ K L L (cochainMap2 ι a) x y z) ∧
    (∀ (a : twoCochain K L L) (x y z : L),
      π (d₂₃ K L L a x y z) = d₂₃ K L (L ⧸ Z) (cochainMap2 π a) x y z) := by
  intro Z ι π
  rcases exists_linear_section (K := K) (L := L) with ⟨s, hs⟩
  have hπ_s : ∀ q : L ⧸ Z, π (s q) = q := fun q => congrArg (fun f : (L ⧸ Z) →ₗ[K] (L ⧸ Z) => f q) hs
  have hker_eq : LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LieModuleHom.coe_toLinearMap, ι, π]
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr hz
    · intro hx
      exact ⟨⟨x, (LieSubmodule.Quotient.mk_eq_zero').mp hx⟩, rfl⟩
  refine ⟨Subtype.coe_injective, lie_quot_mk_surjective _, hker_eq, ?_, ?_, ?_, ?_, ?_, ?_,
    cochainMap1_comp_d01 ι, cochainMap1_comp_d01 π,
    cochainMap2_comp_d₁₂ ι, cochainMap2_comp_d₁₂ π,
    map_d₂₃ ι, map_d₂₃ π⟩
  · exact cochainMap1_injective ι Subtype.coe_injective
  · intro f
    refine ⟨s ∘ₗ f, ?_⟩
    ext x
    exact hπ_s (f x)
  · ext g
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨f, rfl⟩
      ext x
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr (f x).2
    · intro hg
      have hmem : ∀ x : L, g x ∈ Z := fun x =>
        (LieSubmodule.Quotient.mk_eq_zero').mp (congrArg (fun q : oneCochain K L (L ⧸ Z) => q x) hg)
      refine ⟨{ toFun := fun x => ⟨g x, hmem x⟩,
                 map_add' := fun a b => Subtype.ext (g.map_add a b),
                 map_smul' := fun r a => Subtype.ext (g.map_smul r a) }, ?_⟩
      ext x
      rfl
  · exact cochainMap2_injective ι Subtype.coe_injective
  · intro c
    refine ⟨⟨LinearMap.llcomp K L (L →ₗ[K] (L ⧸ Z)) (L →ₗ[K] L)
        (LinearMap.llcomp K L (L ⧸ Z) L s) c.1,
      fun x => by
        change s (c x x) = 0
        rw [twoCochain_alt c x, map_zero]⟩, ?_⟩
    ext x y
    exact hπ_s (c x y)
  · ext c
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      ext x y
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr (a x y).2
    · intro hc
      have hmem : ∀ x y : L, c x y ∈ Z := fun x y =>
        (LieSubmodule.Quotient.mk_eq_zero').mp (congrArg (fun q : twoCochain K L (L ⧸ Z) => q x y) hc)
      refine ⟨⟨
        { toFun := fun x =>
          { toFun := fun y => ⟨c x y, hmem x y⟩,
            map_add' := fun a b => Subtype.ext ((c.1 x).map_add a b),
            map_smul' := fun r a => Subtype.ext ((c.1 x).map_smul r a) },
          map_add' := fun a b => LinearMap.ext fun y => Subtype.ext (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; rfl),
          map_smul' := fun r a => LinearMap.ext fun y => Subtype.ext (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul]; rfl) },
        fun x => by ext; exact twoCochain_alt c x⟩, ?_⟩
      ext x y
      rfl

/-! ### Part 3: Long Exact Sequence in Cohomology -/

private lemma d₁₂_comp_d01 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    d₁₂ R L M ∘ₗ d01 R L M = 0 := by
  ext m x y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d01]
  change ⁅x, ⁅y, m⁆⁆ - ⁅y, ⁅x, m⁆⁆ - ⁅⁅x, y⁆, m⁆ = 0
  rw [lie_lie]
  abel

private lemma twoCochainToAlt_injective (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Function.Injective (twoCochainToAlt R L M) := by
  intro a b h
  ext x y
  exact congrArg (fun f : L [⋀^Fin 2]→ₗ[R] M => f ![x, y]) h

private lemma Z0_self_eq_center (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    ∀ x : L, x ∈ Z0 R L L ↔ x ∈ LieAlgebra.center R L := by
  intro x
  rw [Z0, LinearMap.mem_ker, mem_center_iff]
  constructor
  · intro h y
    exact congrArg (fun f : oneCochain R L L => f y) h
  · intro h
    ext y
    exact h y

private noncomputable def les_s (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    (L ⧸ LieAlgebra.center K L) →ₗ[K] L :=
  Classical.choose (exists_linear_section (K := K) (L := L))

private lemma les_hπ_s (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (q : L ⧸ LieAlgebra.center K L) :
    LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (les_s K L q) = q :=
  congrArg (fun f : (L ⧸ LieAlgebra.center K L) →ₗ[K] (L ⧸ LieAlgebra.center K L) => f q)
    (Classical.choose_spec (exists_linear_section (K := K) (L := L)))

private noncomputable def les_ι0 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z0 K L (LieAlgebra.center K L) →ₗ[K] Z0 K L L where
  toFun z := ⟨LieSubmodule.incl (LieAlgebra.center K L) z.1, (Z0_self_eq_center K L _).mpr z.1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def les_π0 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z0 K L L →ₗ[K] Z0 K L (L ⧸ LieAlgebra.center K L) := 0

private lemma les_δ0_mem (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (q : Z0 K L (L ⧸ LieAlgebra.center K L)) (y : L) :
    ⁅y, les_s K L q.1⁆ ∈ LieAlgebra.center K L := by
  rw [← LieSubmodule.Quotient.mk_eq_zero']
  change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) ⁅y, les_s K L q.1⁆ = 0
  rw [(LieSubmodule.Quotient.mk' (LieAlgebra.center K L)).map_lie, les_hπ_s]
  exact congrArg (fun f : oneCochain K L (L ⧸ LieAlgebra.center K L) => f y)
    (LinearMap.mem_ker.mp q.2)

private noncomputable def les_δ0_pre (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (q : Z0 K L (L ⧸ LieAlgebra.center K L)) :
    oneCochain K L (LieAlgebra.center K L) where
  toFun y := ⟨⁅y, les_s K L q.1⁆, les_δ0_mem K L q y⟩
  map_add' _ _ := by ext; simp [add_lie]
  map_smul' _ _ := by ext; simp [smul_lie]

private lemma les_δ0_cyc (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (q : Z0 K L (L ⧸ LieAlgebra.center K L)) :
    les_δ0_pre K L q ∈ Z1 K L (LieAlgebra.center K L) := by
  rw [Z1, LinearMap.mem_ker]
  apply cochainMap2_injective (LieSubmodule.incl (LieAlgebra.center K L)) Subtype.coe_injective
  rw [map_zero, ← LinearMap.comp_apply (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))),
    cochainMap2_comp_d₁₂]
  have hcomp : cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ0_pre K L q) =
      d01 K L L (les_s K L q.1) := by ext y; rfl
  rw [LinearMap.comp_apply, hcomp]
  exact congrArg (fun f : L →ₗ[K] twoCochain K L L => f (les_s K L q.1)) (d₁₂_comp_d01 K L L)

private noncomputable def les_δ0 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z0 K L (L ⧸ LieAlgebra.center K L) →ₗ[K] H1 K L (LieAlgebra.center K L) where
  toFun q := Submodule.Quotient.mk ⟨les_δ0_pre K L q, les_δ0_cyc K L q⟩
  map_add' q₁ q₂ := by
    rw [← Submodule.Quotient.mk_add]
    congr 1; ext y; simp [les_δ0_pre, lie_add]
  map_smul' r q := by
    rw [← Submodule.Quotient.mk_smul]
    congr 1; ext y; simp [les_δ0_pre, lie_smul]

private lemma les_Z1_ι (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (f : Z1 K L (LieAlgebra.center K L)) :
    cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) f.1 ∈ Z1 K L L := by
  rw [Z1, LinearMap.mem_ker, ← LinearMap.comp_apply (d₁₂ K L L), ← cochainMap2_comp_d₁₂]
  rw [LinearMap.comp_apply, LinearMap.mem_ker.mp f.2, map_zero]

private noncomputable def les_ι1_Z (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z1 K L (LieAlgebra.center K L) →ₗ[K] Z1 K L L where
  toFun f := ⟨cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) f.1, les_Z1_ι K L f⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma les_B1_ι (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    (B1 K L (LieAlgebra.center K L)).comap (Z1 K L (LieAlgebra.center K L)).subtype ≤
      ((B1 K L L).comap (Z1 K L L).subtype).comap (les_ι1_Z K L) := by
  rintro ⟨f, hf⟩ ⟨z, hz⟩
  refine ⟨LieSubmodule.incl (LieAlgebra.center K L) z, ?_⟩
  exact LinearMap.ext fun x => congrArg (LieSubmodule.incl (LieAlgebra.center K L))
    (congrArg (fun g : oneCochain K L (LieAlgebra.center K L) => g x) hz)

private noncomputable def les_ι1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    H1 K L (LieAlgebra.center K L) →ₗ[K] H1 K L L :=
  Submodule.mapQ _ _ (les_ι1_Z K L) (les_B1_ι K L)

private lemma les_Z1_π (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (f : Z1 K L L) :
    cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)) f.1 ∈
      Z1 K L (L ⧸ LieAlgebra.center K L) := by
  rw [Z1, LinearMap.mem_ker, ← LinearMap.comp_apply (d₁₂ K L (L ⧸ LieAlgebra.center K L)),
    ← cochainMap2_comp_d₁₂]
  rw [LinearMap.comp_apply, LinearMap.mem_ker.mp f.2, map_zero]

private noncomputable def les_π1_Z (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z1 K L L →ₗ[K] Z1 K L (L ⧸ LieAlgebra.center K L) where
  toFun f := ⟨cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)) f.1, les_Z1_π K L f⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma les_B1_π (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    (B1 K L L).comap (Z1 K L L).subtype ≤
      ((B1 K L (L ⧸ LieAlgebra.center K L)).comap
        (Z1 K L (L ⧸ LieAlgebra.center K L)).subtype).comap (les_π1_Z K L) := by
  rintro ⟨f, hf⟩ ⟨x, hx⟩
  refine ⟨LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x, ?_⟩
  apply LinearMap.ext; intro y
  change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (d01 K L L x y) =
    LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (f y)
  exact congrArg (fun w : oneCochain K L L =>
    LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (w y)) hx

private noncomputable def les_π1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    H1 K L L →ₗ[K] H1 K L (L ⧸ LieAlgebra.center K L) :=
  Submodule.mapQ _ _ (les_π1_Z K L) (les_B1_π K L)

private lemma les_δ1_mem (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (f : Z1 K L (L ⧸ LieAlgebra.center K L)) (x y : L) :
    d₁₂ K L L (les_s K L ∘ₗ f.1) x y ∈ LieAlgebra.center K L := by
  rw [← LieSubmodule.Quotient.mk_eq_zero']
  change (cochainMap2 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L))
    (d₁₂ K L L (les_s K L ∘ₗ f.1))) x y = 0
  rw [← LinearMap.comp_apply (cochainMap2 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L))),
    cochainMap2_comp_d₁₂]
  have hcomp : cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L))
      (les_s K L ∘ₗ f.1) = f.1 := by ext z; exact les_hπ_s K L (f.1 z)
  rw [LinearMap.comp_apply, hcomp, LinearMap.mem_ker.mp f.2]
  rfl

private noncomputable def les_δ1_pre (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (f : Z1 K L (L ⧸ LieAlgebra.center K L)) : twoCochain K L (LieAlgebra.center K L) :=
  ⟨{ toFun := fun x =>
      { toFun := fun y => ⟨d₁₂ K L L (les_s K L ∘ₗ f.1) x y, les_δ1_mem K L f x y⟩,
        map_add' := fun a b => Subtype.ext ((d₁₂ K L L (les_s K L ∘ₗ f.1) x).map_add a b),
        map_smul' := fun r a => Subtype.ext ((d₁₂ K L L (les_s K L ∘ₗ f.1) x).map_smul r a) },
      map_add' := fun a b => LinearMap.ext fun y => Subtype.ext (congrArg (fun g : L →ₗ[K] L => g y)
        ((d₁₂ K L L (les_s K L ∘ₗ f.1)).1.map_add a b)),
      map_smul' := fun r a => LinearMap.ext fun y => Subtype.ext (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul]; rfl) },
    fun x => by ext; exact twoCochain_alt _ x⟩

private lemma les_δ1_cyc (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (f : Z1 K L (L ⧸ LieAlgebra.center K L)) :
    twoCochainToAlt K L (LieAlgebra.center K L) (les_δ1_pre K L f) ∈
      Z2 K L (LieAlgebra.center K L) := by
  refine ⟨les_δ1_pre K L f, ?_, rfl⟩
  change d₂₃ _ _ _ _ = 0
  ext x y z
  change LieSubmodule.incl (LieAlgebra.center K L)
    (d₂₃ K L (LieAlgebra.center K L) (les_δ1_pre K L f) x y z) = 0
  rw [map_d₂₃]
  have hco : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f) =
      d₁₂ K L L (les_s K L ∘ₗ f.1) := by ext a b; rfl
  rw [hco]
  exact congrArg (fun w : oneCochain K L L →ₗ[K] L →ₗ[K] L →ₗ[K] L →ₗ[K] L =>
    w (les_s K L ∘ₗ f.1) x y z) (d₂₃_comp_d₁₂ K L L)

private noncomputable def les_δ1_Z (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z1 K L (L ⧸ LieAlgebra.center K L) →ₗ[K] Z2 K L (LieAlgebra.center K L) where
  toFun f := ⟨twoCochainToAlt K L (LieAlgebra.center K L) (les_δ1_pre K L f), les_δ1_cyc K L f⟩
  map_add' f₁ f₂ := Subtype.ext (AlternatingMap.ext fun v => Subtype.ext (by
    change (((d₁₂ K L L (les_s K L ∘ₗ (f₁ + f₂).1)) (v 0)) (v 1)) =
      (((d₁₂ K L L (les_s K L ∘ₗ f₁.1)) (v 0)) (v 1)) +
      (((d₁₂ K L L (les_s K L ∘ₗ f₂.1)) (v 0)) (v 1))
    simp only [Submodule.coe_add, LinearMap.comp_add, map_add]; rfl))
  map_smul' r f := Subtype.ext (AlternatingMap.ext fun v => Subtype.ext (by
    change (((d₁₂ K L L (les_s K L ∘ₗ (r • f).1)) (v 0)) (v 1)) =
      r • (((d₁₂ K L L (les_s K L ∘ₗ f.1)) (v 0)) (v 1))
    simp only [SetLike.val_smul, LinearMap.comp_smul, map_smul]; rfl))

private lemma les_δ1_B1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    (B1 K L (L ⧸ LieAlgebra.center K L)).comap (Z1 K L (L ⧸ LieAlgebra.center K L)).subtype ≤
      ((B2 K L (LieAlgebra.center K L)).comap
        (Z2 K L (LieAlgebra.center K L)).subtype).comap (les_δ1_Z K L) := by
  rintro ⟨f, hf⟩ ⟨q, hq⟩
  have hq_eq : f = d01 K L (L ⧸ LieAlgebra.center K L) q := hq.symm
  have hdiff_mem : ∀ y : L, ((les_s K L ∘ₗ f) - d01 K L L (les_s K L q)) y ∈
      LieAlgebra.center K L := by
    intro y
    rw [← LieSubmodule.Quotient.mk_eq_zero']
    change LieSubmodule.Quotient.mk' (LieAlgebra.center K L)
      (les_s K L (f y) - ⁅y, les_s K L q⁆) = 0
    rw [map_sub, les_hπ_s, (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)).map_lie, les_hπ_s]
    have hfy := congrArg (fun w : oneCochain K L (L ⧸ LieAlgebra.center K L) => w y) hq_eq
    change f y = ⁅y, q⁆ at hfy
    rw [hfy, sub_self]
  let h : oneCochain K L (LieAlgebra.center K L) :=
    { toFun := fun y => ⟨((les_s K L ∘ₗ f) - d01 K L L (les_s K L q)) y, hdiff_mem y⟩
      map_add' := fun _ _ => by ext; simp; abel
      map_smul' := fun _ _ => by ext; simp }
  refine ⟨d₁₂ K L (LieAlgebra.center K L) h, ⟨h, rfl⟩, ?_⟩
  change twoCochainToAlt K L (LieAlgebra.center K L) (d₁₂ K L (LieAlgebra.center K L) h) =
    twoCochainToAlt K L (LieAlgebra.center K L) (les_δ1_pre K L ⟨f, hf⟩)
  apply congrArg (twoCochainToAlt K L (LieAlgebra.center K L))
  apply cochainMap2_injective (LieSubmodule.incl (LieAlgebra.center K L)) Subtype.coe_injective
  rw [← LinearMap.comp_apply (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))),
    cochainMap2_comp_d₁₂]
  have hco : cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) h =
      (les_s K L ∘ₗ f) - d01 K L L (les_s K L q) := by ext y; rfl
  have hco2 : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L ⟨f, hf⟩) =
      d₁₂ K L L (les_s K L ∘ₗ f) := by ext a b; rfl
  rw [LinearMap.comp_apply, hco, map_sub,
    ← LinearMap.comp_apply (d₁₂ K L L) (d01 K L L), d₁₂_comp_d01, LinearMap.zero_apply]
  ext a b
  simp [hco2]

private noncomputable def les_δ1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    H1 K L (L ⧸ LieAlgebra.center K L) →ₗ[K] H2 K L (LieAlgebra.center K L) :=
  Submodule.mapQ _ _ (les_δ1_Z K L) (les_δ1_B1 K L)

private lemma les_Z2_ι (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (a : Z2 K L (LieAlgebra.center K L)) :
    ∃ c : twoCochain K L (LieAlgebra.center K L),
      twoCochainToAlt K L (LieAlgebra.center K L) c = a.1 ∧
      twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c) ∈ Z2 K L L := by
  rcases a with ⟨a, c, hc, rfl⟩
  refine ⟨c, rfl, cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c, ?_, rfl⟩
  change d₂₃ _ _ _ _ = 0
  ext x y z
  rw [← map_d₂₃ (LieSubmodule.incl (LieAlgebra.center K L)) c x y z]
  have hc0 : d₂₃ K L (LieAlgebra.center K L) c x y z = 0 :=
    congrArg (fun w : L →ₗ[K] L →ₗ[K] L →ₗ[K] (LieAlgebra.center K L) => w x y z)
      (LinearMap.mem_ker.mp hc)
  rw [hc0, map_zero]
  rfl

private noncomputable def les_ι2_Z (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Z2 K L (LieAlgebra.center K L) →ₗ[K] Z2 K L L where
  toFun a :=
    let c := Classical.choose (les_Z2_ι K L a)
    ⟨twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c),
      (Classical.choose_spec (les_Z2_ι K L a)).2⟩
  map_add' a₁ a₂ := by
    ext v
    have h1 := (Classical.choose_spec (les_Z2_ι K L a₁)).1
    have h2 := (Classical.choose_spec (les_Z2_ι K L a₂)).1
    have h12 := (Classical.choose_spec (les_Z2_ι K L (a₁ + a₂))).1
    have hsum : Classical.choose (les_Z2_ι K L (a₁ + a₂)) =
        Classical.choose (les_Z2_ι K L a₁) + Classical.choose (les_Z2_ι K L a₂) := by
      apply twoCochainToAlt_injective K L (LieAlgebra.center K L)
      rw [map_add, h1, h2, h12]
      rfl
    simp only [hsum, map_add]
    rfl
  map_smul' r a := by
    ext v
    have h1 := (Classical.choose_spec (les_Z2_ι K L a)).1
    have hr := (Classical.choose_spec (les_Z2_ι K L (r • a))).1
    have hsm : Classical.choose (les_Z2_ι K L (r • a)) = r • Classical.choose (les_Z2_ι K L a) := by
      apply twoCochainToAlt_injective K L (LieAlgebra.center K L)
      rw [map_smul, h1, hr]
      rfl
    simp only [SetLike.val_smul, RingHom.id_apply, hsm, map_smul]

private lemma les_B2_ι (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    (B2 K L (LieAlgebra.center K L)).comap (Z2 K L (LieAlgebra.center K L)).subtype ≤
      ((B2 K L L).comap (Z2 K L L).subtype).comap (les_ι2_Z K L) := by
  rintro ⟨a, ha⟩ ⟨f, ⟨g, rfl⟩, hfa⟩
  refine ⟨d₁₂ K L L (cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) g),
    ⟨cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) g, rfl⟩, ?_⟩
  have hc_eq : Classical.choose (les_Z2_ι K L ⟨a, ha⟩) =
      d₁₂ K L (LieAlgebra.center K L) g := by
    apply twoCochainToAlt_injective K L (LieAlgebra.center K L)
    exact (Classical.choose_spec (les_Z2_ι K L ⟨a, ha⟩)).1.trans hfa.symm
  symm
  change twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))
    (Classical.choose (les_Z2_ι K L ⟨a, ha⟩))) =
    twoCochainToAlt K L L (d₁₂ K L L (cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) g))
  rw [hc_eq, ← LinearMap.comp_apply (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))),
    cochainMap2_comp_d₁₂]
  rfl

private noncomputable def les_ι2 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    H2 K L (LieAlgebra.center K L) →ₗ[K] H2 K L L :=
  Submodule.mapQ _ _ (les_ι2_Z K L) (les_B2_ι K L)

private lemma les_δ0_char (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (q : Z0 K L (L ⧸ LieAlgebra.center K L)) (x : L) (c : Z1 K L (LieAlgebra.center K L))
    (hpx : LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x = q.1)
    (hc : cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) c.1 = d01 K L L x) :
    les_δ0 K L q = Submodule.Quotient.mk c := by
  dsimp [les_δ0]
  congr 1
  ext y
  have hdiff : x - les_s K L q.1 ∈ LieAlgebra.center K L := by
    rw [← LieSubmodule.Quotient.mk_eq_zero']
    change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (x - les_s K L q.1) = 0
    rw [map_sub, hpx, les_hπ_s, sub_self]
  have h0 : ⁅y, x - les_s K L q.1⁆ = 0 := (mem_center_iff (x - les_s K L q.1)).mp hdiff y
  rw [lie_sub, sub_eq_zero] at h0
  have hcy := congrArg (fun w : oneCochain K L L => w y) hc
  change LieSubmodule.incl (LieAlgebra.center K L) (c.1 y) = ⁅y, x⁆ at hcy
  exact h0.symm.trans hcy.symm

private lemma les_δ1_char (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (f : Z1 K L (L ⧸ LieAlgebra.center K L)) (g : oneCochain K L L)
    (c : twoCochain K L (LieAlgebra.center K L))
    (hc : twoCochainToAlt K L (LieAlgebra.center K L) c ∈ Z2 K L (LieAlgebra.center K L))
    (hpg : cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)) g = f.1)
    (hcg : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c = d₁₂ K L L g) :
    les_δ1 K L (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨twoCochainToAlt K L (LieAlgebra.center K L) c, hc⟩ := by
  change Submodule.Quotient.mk (les_δ1_Z K L f) =
    Submodule.Quotient.mk ⟨twoCochainToAlt K L (LieAlgebra.center K L) c, hc⟩
  rw [Submodule.Quotient.eq]
  have hdiff_mem : ∀ y : L, (les_s K L ∘ₗ f.1 - g) y ∈ LieAlgebra.center K L := by
    intro y
    rw [← LieSubmodule.Quotient.mk_eq_zero']
    change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (les_s K L (f.1 y) - g y) = 0
    rw [map_sub, les_hπ_s]
    have hgy := congrArg (fun w : oneCochain K L (L ⧸ LieAlgebra.center K L) => w y) hpg
    change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (g y) = f.1 y at hgy
    rw [hgy, sub_self]
  let h : oneCochain K L (LieAlgebra.center K L) :=
    { toFun := fun y => ⟨(les_s K L ∘ₗ f.1 - g) y, hdiff_mem y⟩
      map_add' := fun _ _ => by ext; simp; abel
      map_smul' := fun _ _ => by ext; simp }
  refine ⟨d₁₂ K L (LieAlgebra.center K L) h, ⟨h, rfl⟩, ?_⟩
  apply AlternatingMap.ext; intro v; apply Subtype.ext
  change (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))
      (d₁₂ K L (LieAlgebra.center K L) h)) (v 0) (v 1) =
    (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f)) (v 0) (v 1) -
      (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c) (v 0) (v 1)
  have hco : cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) h =
      les_s K L ∘ₗ f.1 - g := by ext y; rfl
  have hco2 : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f) =
      d₁₂ K L L (les_s K L ∘ₗ f.1) := by ext a b; rfl
  rw [← LinearMap.comp_apply (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))),
    cochainMap2_comp_d₁₂, LinearMap.comp_apply, hco, map_sub, hco2, hcg]
  rfl

private lemma les_ι2_char (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (a : twoCochain K L (LieAlgebra.center K L))
    (ha : twoCochainToAlt K L (LieAlgebra.center K L) a ∈ Z2 K L (LieAlgebra.center K L))
    (ha' : twoCochainToAlt K L L
      (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) a) ∈ Z2 K L L) :
    les_ι2 K L (Submodule.Quotient.mk ⟨twoCochainToAlt K L (LieAlgebra.center K L) a, ha⟩) =
      Submodule.Quotient.mk ⟨twoCochainToAlt K L L
        (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) a), ha'⟩ := by
  change Submodule.Quotient.mk (les_ι2_Z K L ⟨twoCochainToAlt K L (LieAlgebra.center K L) a, ha⟩) =
    Submodule.Quotient.mk ⟨twoCochainToAlt K L L
      (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) a), ha'⟩
  congr 1
  ext v
  have hca : Classical.choose (les_Z2_ι K L ⟨twoCochainToAlt K L (LieAlgebra.center K L) a, ha⟩) = a :=
    twoCochainToAlt_injective K L (LieAlgebra.center K L)
      (Classical.choose_spec (les_Z2_ι K L ⟨twoCochainToAlt K L (LieAlgebra.center K L) a, ha⟩)).1
  change twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))
    (Classical.choose (les_Z2_ι K L ⟨twoCochainToAlt K L (LieAlgebra.center K L) a, ha⟩))) v =
    twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) a) v
  rw [hca]

private lemma les_ι0_bij (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Function.Bijective (les_ι0 K L) := by
  have : LieModule.IsTrivial L (LieAlgebra.center K L) := center_isTrivial K L
  constructor
  · intro z₁ z₂ h
    ext
    exact congrArg (fun w : Z0 K L L => w.1) h
  · intro ⟨x, hx⟩
    have hxz : x ∈ LieAlgebra.center K L := (Z0_self_eq_center K L x).mp hx
    refine ⟨⟨⟨x, hxz⟩, ?_⟩, rfl⟩
    rw [Z0, LinearMap.mem_ker]
    apply LinearMap.ext; intro y; apply Subtype.coe_injective
    exact congrArg Subtype.val (trivial_lie_zero L _ y (⟨x, hxz⟩ : LieAlgebra.center K L))

private lemma les_π0_zero (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (x : Z0 K L L) :
    (les_π0 K L x : L ⧸ LieAlgebra.center K L) =
      LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x.1 := by
  change (0 : L ⧸ LieAlgebra.center K L) = LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x.1
  symm
  exact (LieSubmodule.Quotient.mk_eq_zero').mpr ((Z0_self_eq_center K L x.1).mp x.2)

private lemma les_δ0_inj (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    Function.Injective (les_δ0 K L) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hmem : les_δ0_pre K L q ∈ B1 K L (LieAlgebra.center K L) := by
    change Submodule.Quotient.mk ⟨les_δ0_pre K L q, les_δ0_cyc K L q⟩ =
      (0 : H1 K L (LieAlgebra.center K L)) at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  rw [(part1_center_trivial K L).2.2.1, Submodule.mem_bot] at hmem
  have hs_z : les_s K L q.1 ∈ LieAlgebra.center K L := by
    rw [mem_center_iff]
    intro y
    exact congrArg Subtype.val
      (congrArg (fun w : oneCochain K L (LieAlgebra.center K L) => w y) hmem)
  ext
  rw [← les_hπ_s K L q.1]
  exact (LieSubmodule.Quotient.mk_eq_zero').mpr hs_z

private lemma les_hr_δ0_k_ι1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    LinearMap.range (les_δ0 K L) = LinearMap.ker (les_ι1 K L) := by
  ext x
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq]
    change les_ι1 K L (les_δ0 K L q) = 0
    dsimp [les_δ0]
    change Submodule.Quotient.mk (les_ι1_Z K L ⟨_, les_δ0_cyc K L q⟩) = 0
    rw [Submodule.Quotient.mk_eq_zero _]
    refine ⟨les_s K L q.1, ?_⟩
    ext y; rfl
  · intro hf
    change Submodule.Quotient.mk (les_ι1_Z K L f) = 0 at hf
    rw [Submodule.Quotient.mk_eq_zero _] at hf
    rcases hf with ⟨x, hx⟩
    have hx_inv : LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x ∈
        Z0 K L (L ⧸ LieAlgebra.center K L) := by
      rw [Z0, LinearMap.mem_ker]
      ext y
      change ⁅y, LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x⁆ = 0
      rw [← (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)).map_lie]
      have hxy := congrArg (fun w : oneCochain K L L => w y) hx
      change ⁅y, x⁆ = LieSubmodule.incl (LieAlgebra.center K L) (f.1 y) at hxy
      rw [hxy]
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr (f.1 y).2
    refine ⟨⟨LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x, hx_inv⟩, ?_⟩
    exact les_δ0_char K L ⟨LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x, hx_inv⟩ x f rfl hx.symm

private lemma les_hr_ι1_k_π1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    LinearMap.range (les_ι1 K L) = LinearMap.ker (les_π1 K L) := by
  ext x
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy]
    rcases Submodule.Quotient.mk_surjective _ y with ⟨g, rfl⟩
    change Submodule.Quotient.mk (les_π1_Z K L (les_ι1_Z K L g)) = 0
    rw [Submodule.Quotient.mk_eq_zero _]
    refine ⟨0, ?_⟩
    ext z
    change ⁅z, (0 : L ⧸ LieAlgebra.center K L)⁆ =
      LieSubmodule.Quotient.mk' (LieAlgebra.center K L)
        (LieSubmodule.incl (LieAlgebra.center K L) (g.1 z))
    rw [lie_zero]
    symm
    exact (LieSubmodule.Quotient.mk_eq_zero').mpr (g.1 z).2
  · intro hf
    change Submodule.Quotient.mk (les_π1_Z K L f) = 0 at hf
    rw [Submodule.Quotient.mk_eq_zero _] at hf
    rcases hf with ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := lie_quot_mk_surjective (LieAlgebra.center K L) q
    have hmem : ∀ y : L, (f.1 - d01 K L L x) y ∈ LieAlgebra.center K L := by
      intro y
      rw [← LieSubmodule.Quotient.mk_eq_zero']
      change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (f.1 y - ⁅y, x⁆) = 0
      rw [map_sub, (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)).map_lie]
      have hqy := congrArg (fun w : oneCochain K L (L ⧸ LieAlgebra.center K L) => w y) hq
      change ⁅y, LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x⁆ =
        LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (f.1 y) at hqy
      rw [hqy, sub_self]
    let g_pre : oneCochain K L (LieAlgebra.center K L) :=
      { toFun := fun y => ⟨(f.1 - d01 K L L x) y, hmem y⟩
        map_add' := fun _ _ => by ext; simp; abel
        map_smul' := fun _ _ => by ext; simp }
    have hg_cyc : g_pre ∈ Z1 K L (LieAlgebra.center K L) := by
      rw [Z1, LinearMap.mem_ker]
      apply cochainMap2_injective (LieSubmodule.incl (LieAlgebra.center K L)) Subtype.coe_injective
      rw [map_zero, ← LinearMap.comp_apply (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))),
        cochainMap2_comp_d₁₂]
      have hco : cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) g_pre =
          f.1 - d01 K L L x := by ext y; rfl
      rw [LinearMap.comp_apply, hco, map_sub, LinearMap.mem_ker.mp f.2,
        ← LinearMap.comp_apply (d₁₂ K L L) (d01 K L L), d₁₂_comp_d01, LinearMap.zero_apply]
      ext a b; simp
    refine ⟨Submodule.Quotient.mk ⟨g_pre, hg_cyc⟩, ?_⟩
    change Submodule.Quotient.mk (les_ι1_Z K L ⟨g_pre, hg_cyc⟩) = Submodule.Quotient.mk f
    rw [Submodule.Quotient.eq]
    refine ⟨-x, ?_⟩
    ext y
    change ⁅y, -x⁆ = (f.1 y - ⁅y, x⁆) - f.1 y
    rw [lie_neg]
    abel

private lemma les_hr_π1_k_δ1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    LinearMap.range (les_π1 K L) = LinearMap.ker (les_δ1 K L) := by
  ext x
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ y
    have h0 : twoCochainToAlt K L (LieAlgebra.center K L)
        (0 : twoCochain K L (LieAlgebra.center K L)) ∈ Z2 K L (LieAlgebra.center K L) := by
      rw [LinearMap.map_zero]; exact Submodule.zero_mem _
    have hg0 : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L))
        (0 : twoCochain K L (LieAlgebra.center K L)) = d₁₂ K L L g.1 := by
      rw [LinearMap.map_zero]
      exact (LinearMap.mem_ker.mp g.2).symm
    have h_eq : les_δ1 K L (Submodule.Quotient.mk (les_π1_Z K L g)) =
        Submodule.Quotient.mk ⟨twoCochainToAlt K L (LieAlgebra.center K L) 0, h0⟩ :=
      les_δ1_char K L (les_π1_Z K L g) g.1 0 h0 rfl hg0
    have h1 : les_δ1 K L (Submodule.Quotient.mk f) = les_δ1 K L (les_π1 K L y) :=
      congrArg (les_δ1 K L) hy.symm
    have h2 : les_δ1 K L (les_π1 K L y) = les_δ1 K L (les_π1 K L (Submodule.Quotient.mk g)) :=
      congrArg (les_δ1 K L ∘ₗ les_π1 K L) hg.symm
    have h3 : les_δ1 K L (les_π1 K L (Submodule.Quotient.mk g)) =
        les_δ1 K L (Submodule.Quotient.mk (les_π1_Z K L g)) := rfl
    have h4 : (Submodule.Quotient.mk ⟨twoCochainToAlt K L (LieAlgebra.center K L) 0, h0⟩ :
        H2 K L (LieAlgebra.center K L)) = 0 := by
      simp only [map_zero]; exact Submodule.Quotient.mk_zero _
    exact h1.trans (h2.trans (h3.trans (h_eq.trans h4)))
  · intro hf
    change Submodule.Quotient.mk (les_δ1_Z K L f) = 0 at hf
    rw [Submodule.Quotient.mk_eq_zero _] at hf
    rcases hf with ⟨_, ⟨h, rfl⟩, hh⟩
    have hco : les_δ1_pre K L f = d₁₂ K L (LieAlgebra.center K L) h :=
      twoCochainToAlt_injective K L (LieAlgebra.center K L) hh.symm
    have hg_cyc : (les_s K L ∘ₗ f.1) -
        cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L)) h ∈ Z1 K L L := by
      rw [Z1, LinearMap.mem_ker, map_sub,
        ← LinearMap.comp_apply (d₁₂ K L L) (cochainMap1 (LieSubmodule.incl (LieAlgebra.center K L))),
        ← cochainMap2_comp_d₁₂, LinearMap.comp_apply, ← hco]
      have hco2 : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f) =
          d₁₂ K L L (les_s K L ∘ₗ f.1) := by ext a b; rfl
      rw [hco2, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨_, hg_cyc⟩, ?_⟩
    change Submodule.Quotient.mk (les_π1_Z K L ⟨_, hg_cyc⟩) = Submodule.Quotient.mk f
    congr 1
    ext y
    change LieSubmodule.Quotient.mk' (LieAlgebra.center K L)
      (les_s K L (f.1 y) - LieSubmodule.incl (LieAlgebra.center K L) (h y)) = f.1 y
    rw [map_sub]
    change LieSubmodule.Quotient.mk' (LieAlgebra.center K L) (les_s K L (f.1 y)) -
      LieSubmodule.Quotient.mk (h y).1 = f.1 y
    rw [les_hπ_s, (LieSubmodule.Quotient.mk_eq_zero').mpr (h y).2, sub_zero]

private lemma les_hr_δ1_k_ι2 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    LinearMap.range (les_δ1 K L) = LinearMap.ker (les_ι2 K L) := by
  ext x
  rcases Submodule.Quotient.mk_surjective _ x with ⟨a, rfl⟩
  rcases a with ⟨a_alt, c, hc_cyc, rfl⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨f, rfl⟩
    rw [← hy]
    have ha' : twoCochainToAlt K L L
        (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f)) ∈ Z2 K L L := by
      refine ⟨cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f), ?_, rfl⟩
      change d₂₃ _ _ _ _ = 0
      ext p q r
      rw [← map_d₂₃ (LieSubmodule.incl (LieAlgebra.center K L))]
      have hcyc : d₂₃ K L (LieAlgebra.center K L) (les_δ1_pre K L f) p q r = 0 :=
        congrArg (fun w : L →ₗ[K] L →ₗ[K] L →ₗ[K] (LieAlgebra.center K L) => w p q r)
          (LinearMap.mem_ker.mp (les_δ1_cyc K L f |> fun ⟨c', hc', heq⟩ => by
            have := twoCochainToAlt_injective K L (LieAlgebra.center K L) heq; rwa [← this]))
      rw [hcyc, map_zero]; rfl
    change les_ι2 K L (Submodule.Quotient.mk
      ⟨twoCochainToAlt K L (LieAlgebra.center K L) (les_δ1_pre K L f), les_δ1_cyc K L f⟩) = 0
    rw [les_ι2_char K L (les_δ1_pre K L f) (les_δ1_cyc K L f) ha', Submodule.Quotient.mk_eq_zero _]
    refine ⟨_, ⟨les_s K L ∘ₗ f.1, rfl⟩, ?_⟩
    ext v
    have hco2 : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f) =
        d₁₂ K L L (les_s K L ∘ₗ f.1) := by ext p q; rfl
    change (twoCochainToAlt K L L (d₁₂ K L L (les_s K L ∘ₗ f.1))) v =
      (twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) (les_δ1_pre K L f))) v
    rw [hco2]
  · intro ha
    have ha' : twoCochainToAlt K L L
        (cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c) ∈ Z2 K L L := by
      refine ⟨cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c, ?_, rfl⟩
      change d₂₃ _ _ _ _ = 0
      ext p q r
      rw [← map_d₂₃ (LieSubmodule.incl (LieAlgebra.center K L))]
      have hcyc : d₂₃ K L (LieAlgebra.center K L) c p q r = 0 :=
        congrArg (fun w : L →ₗ[K] L →ₗ[K] L →ₗ[K] (LieAlgebra.center K L) => w p q r)
          (LinearMap.mem_ker.mp hc_cyc)
      rw [hcyc, map_zero]; rfl
    rw [les_ι2_char K L c ⟨c, hc_cyc, rfl⟩ ha', Submodule.Quotient.mk_eq_zero _] at ha
    rcases ha with ⟨_, ⟨g, rfl⟩, hg⟩
    have hg_eq : cochainMap2 (LieSubmodule.incl (LieAlgebra.center K L)) c = d₁₂ K L L g :=
      twoCochainToAlt_injective K L L hg.symm
    have hf_cyc : cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)) g ∈
        Z1 K L (L ⧸ LieAlgebra.center K L) := by
      rw [Z1, LinearMap.mem_ker, ← LinearMap.comp_apply (d₁₂ K L (L ⧸ LieAlgebra.center K L)),
        ← cochainMap2_comp_d₁₂, LinearMap.comp_apply, ← hg_eq]
      ext p q
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr (c p q).2
    refine ⟨Submodule.Quotient.mk
      ⟨cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)) g, hf_cyc⟩, ?_⟩
    exact les_δ1_char K L
      ⟨cochainMap1 (LieSubmodule.Quotient.mk' (LieAlgebra.center K L)) g, hf_cyc⟩
      g c ⟨c, hc_cyc, rfl⟩ rfl hg_eq

private theorem buildLES (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    let Z := LieAlgebra.center K L
    let ι : Z →ₗ⁅K,L⁆ L := LieSubmodule.incl Z
    let π : L →ₗ⁅K,L⁆ L ⧸ Z := LieSubmodule.Quotient.mk' Z
    ∃ (ι0 : Z0 K L Z →ₗ[K] Z0 K L L)
      (π0 : Z0 K L L →ₗ[K] Z0 K L (L ⧸ Z))
      (δ0 : Z0 K L (L ⧸ Z) →ₗ[K] H1 K L Z)
      (ι1 : H1 K L Z →ₗ[K] H1 K L L)
      (π1 : H1 K L L →ₗ[K] H1 K L (L ⧸ Z))
      (δ1 : H1 K L (L ⧸ Z) →ₗ[K] H2 K L Z)
      (ι2 : H2 K L Z →ₗ[K] H2 K L L),
      (∀ z : Z0 K L Z, (ι0 z : L) = ι z.1) ∧
      (∀ x : Z0 K L L, (π0 x : L ⧸ Z) = π x.1) ∧
      (∀ (q : Z0 K L (L ⧸ Z)) (x : L) (c : Z1 K L Z),
        π x = q.1 → cochainMap1 ι c.1 = d01 K L L x →
        δ0 q = Submodule.Quotient.mk c) ∧
      (∀ (f : Z1 K L Z) (hf : cochainMap1 ι f.1 ∈ Z1 K L L),
        ι1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 ι f.1, hf⟩) ∧
      (∀ (f : Z1 K L L) (hf : cochainMap1 π f.1 ∈ Z1 K L (L ⧸ Z)),
        π1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 π f.1, hf⟩) ∧
      (∀ (f : Z1 K L (L ⧸ Z)) (g : oneCochain K L L) (c : twoCochain K L Z)
        (hc : twoCochainToAlt K L Z c ∈ Z2 K L Z),
        cochainMap1 π g = f.1 → cochainMap2 ι c = d₁₂ K L L g →
        δ1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨twoCochainToAlt K L Z c, hc⟩) ∧
      (∀ (a : twoCochain K L Z) (ha : twoCochainToAlt K L Z a ∈ Z2 K L Z)
        (ha' : twoCochainToAlt K L L (cochainMap2 ι a) ∈ Z2 K L L),
        ι2 (Submodule.Quotient.mk ⟨twoCochainToAlt K L Z a, ha⟩) =
          Submodule.Quotient.mk ⟨twoCochainToAlt K L L (cochainMap2 ι a), ha'⟩) ∧
      Function.Bijective ι0 ∧
      π0 = 0 ∧
      Function.Injective δ0 ∧
      LinearMap.range δ0 = LinearMap.ker ι1 ∧
      LinearMap.range ι1 = LinearMap.ker π1 ∧
      LinearMap.range π1 = LinearMap.ker δ1 ∧
      LinearMap.range δ1 = LinearMap.ker ι2 ∧
      (Function.Bijective π1 ↔ Function.Surjective δ0 ∧ Function.Injective ι2) ∧
      (Function.Bijective π1 ↔ ι1 = 0 ∧ δ1 = 0) := by
  intro Z ι π
  have hr_δ0_k_ι1 := les_hr_δ0_k_ι1 K L
  have hr_ι1_k_π1 := les_hr_ι1_k_π1 K L
  have hr_π1_k_δ1 := les_hr_π1_k_δ1 K L
  have hr_δ1_k_ι2 := les_hr_δ1_k_ι2 K L
  have hbij1 : Function.Bijective (les_π1 K L) ↔
      Function.Surjective (les_δ0 K L) ∧ Function.Injective (les_ι2 K L) := by
    rw [Function.Bijective, ← LinearMap.ker_eq_bot (f := les_π1 K L),
      ← LinearMap.range_eq_top (f := les_π1 K L), ← hr_ι1_k_π1, hr_π1_k_δ1]
    constructor
    · rintro ⟨hk, hr⟩
      refine ⟨?_, ?_⟩
      · intro y
        have hy : y ∈ LinearMap.ker (les_ι1 K L) := by
          rw [LinearMap.mem_ker]
          have : les_ι1 K L y ∈ LinearMap.range (les_ι1 K L) := ⟨y, rfl⟩
          rw [hk, Submodule.mem_bot] at this
          exact this
        rw [← hr_δ0_k_ι1] at hy
        exact hy
      · rw [← LinearMap.ker_eq_bot (f := les_ι2 K L), ← hr_δ1_k_ι2, eq_bot_iff]
        rintro z ⟨w, rfl⟩
        have hw : w ∈ LinearMap.ker (les_δ1 K L) := by rw [hr]; trivial
        rw [LinearMap.mem_ker.mp hw, Submodule.mem_bot]
    · rintro ⟨hs0, hi2⟩
      refine ⟨?_, ?_⟩
      · rw [eq_bot_iff]
        rintro y ⟨x, rfl⟩
        rcases hs0 x with ⟨q, rfl⟩
        have hq : les_δ0 K L q ∈ LinearMap.range (les_δ0 K L) := ⟨q, rfl⟩
        rw [hr_δ0_k_ι1, LinearMap.mem_ker] at hq
        rw [hq, Submodule.mem_bot]
      · rw [eq_top_iff]
        intro w _
        rw [LinearMap.mem_ker]
        apply hi2
        rw [map_zero]
        have : les_δ1 K L w ∈ LinearMap.range (les_δ1 K L) := ⟨w, rfl⟩
        rw [hr_δ1_k_ι2, LinearMap.mem_ker] at this
        exact this
  have hbij2 : Function.Bijective (les_π1 K L) ↔ les_ι1 K L = 0 ∧ les_δ1 K L = 0 := by
    rw [hbij1]
    constructor
    · rintro ⟨hs0, hi2⟩
      refine ⟨?_, ?_⟩
      · apply LinearMap.ext; intro x
        rcases hs0 x with ⟨q, rfl⟩
        have hq : les_δ0 K L q ∈ LinearMap.range (les_δ0 K L) := ⟨q, rfl⟩
        rw [hr_δ0_k_ι1, LinearMap.mem_ker] at hq
        exact hq
      · apply LinearMap.ext; intro w
        apply hi2
        rw [LinearMap.zero_apply, map_zero]
        have hw : les_δ1 K L w ∈ LinearMap.range (les_δ1 K L) := ⟨w, rfl⟩
        rw [hr_δ1_k_ι2, LinearMap.mem_ker] at hw
        exact hw
    · rintro ⟨hi1, hd1⟩
      refine ⟨?_, ?_⟩
      · intro x
        have hx : x ∈ LinearMap.ker (les_ι1 K L) := by rw [LinearMap.mem_ker, hi1, LinearMap.zero_apply]
        rw [← hr_δ0_k_ι1] at hx
        exact hx
      · rw [← LinearMap.ker_eq_bot (f := les_ι2 K L), ← hr_δ1_k_ι2, eq_bot_iff]
        rintro z ⟨w, rfl⟩
        rw [hd1, LinearMap.zero_apply, Submodule.mem_bot]
  refine ⟨les_ι0 K L, les_π0 K L, les_δ0 K L, les_ι1 K L, les_π1 K L, les_δ1 K L, les_ι2 K L,
    (fun z => rfl), les_π0_zero K L, les_δ0_char K L, (fun f hf => rfl), (fun f hf => rfl),
    les_δ1_char K L, les_ι2_char K L, les_ι0_bij K L, rfl, les_δ0_inj K L,
    hr_δ0_k_ι1, hr_ι1_k_π1, hr_π1_k_δ1, hr_δ1_k_ι2, hbij1, hbij2⟩

/-! ### Part 4: Centerless and Perfect Lie algebras -/

private lemma part4_centerless (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (hZ : LieAlgebra.center K L = ⊥) :
    Subsingleton (Z0 K L (LieAlgebra.center K L)) ∧
    Subsingleton (H1 K L (LieAlgebra.center K L)) ∧
    Subsingleton (H2 K L (LieAlgebra.center K L)) := by
  have hsubZ : Subsingleton (LieAlgebra.center K L) := by
    refine ⟨fun a b => ?_⟩
    ext
    have ha : (a : L) = 0 := by rw [← LieSubmodule.mem_bot (R := K) (L := L), ← hZ]; exact a.2
    have hb : (b : L) = 0 := by rw [← LieSubmodule.mem_bot (R := K) (L := L), ← hZ]; exact b.2
    rw [ha, hb]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩, ?_, ?_⟩
  · refine ⟨fun a b => ?_⟩
    rcases Submodule.Quotient.mk_surjective _ a with ⟨f, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨g, rfl⟩
    congr 1; apply Subtype.ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
  · refine ⟨fun a b => ?_⟩
    rcases Submodule.Quotient.mk_surjective _ a with ⟨f, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨g, rfl⟩
    congr 1; apply Subtype.ext; apply AlternatingMap.ext; intro v; exact Subsingleton.elim _ _

private lemma part4_perfect (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
    (hperf : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤) :
    Subsingleton (H1 K L (LieAlgebra.center K L)) := by
  refine ⟨fun a b => ?_⟩
  rcases Submodule.Quotient.mk_surjective _ a with ⟨f, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ b with ⟨g, rfl⟩
  have hzero : ∀ w : Z1 K L (LieAlgebra.center K L), w = 0 := by
    intro w
    ext x
    have hx : x ∈ (⊤ : LieIdeal K L) := trivial
    rw [← hperf] at hx
    induction hx using LieSubmodule.lieSpan_induction with
    | mem u hu =>
      rcases hu with ⟨y, z, hy, hz, rfl⟩
      have hd := (part1_center_trivial K L).2.2.2 w.1 y z
      have hker : d₁₂ K L (LieAlgebra.center K L) w.1 y z = 0 :=
        congrArg (fun c : twoCochain K L (LieAlgebra.center K L) => c y z)
          (LinearMap.mem_ker.mp w.2)
      rw [hker] at hd
      exact congrArg Subtype.val (neg_eq_zero.mp hd.symm)
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul c u _ hu => simp [hu]
    | lie y u _ _ =>
      have hd := (part1_center_trivial K L).2.2.2 w.1 y u
      have hker : d₁₂ K L (LieAlgebra.center K L) w.1 y u = 0 :=
        congrArg (fun c : twoCochain K L (LieAlgebra.center K L) => c y u)
          (LinearMap.mem_ker.mp w.2)
      rw [hker] at hd
      exact congrArg Subtype.val (neg_eq_zero.mp hd.symm)
  rw [hzero f, hzero g]

/-! ### Part 5: Explicit 3D Heisenberg Lie algebra witness over ℚ -/

private structure Heis3 : Type where
  vec : Fin 3 → ℚ

private lemma heis_ext {a b : Heis3} (h : a.vec = b.vec) : a = b := by
  cases a; cases b; congr

private instance : Add Heis3 := ⟨fun a b => ⟨a.vec + b.vec⟩⟩
private instance : Zero Heis3 := ⟨⟨0⟩⟩
private instance : Neg Heis3 := ⟨fun a => ⟨-a.vec⟩⟩
private instance : Sub Heis3 := ⟨fun a b => ⟨a.vec - b.vec⟩⟩
private instance : SMul ℕ Heis3 := ⟨fun n a => ⟨n • a.vec⟩⟩
private instance : SMul ℤ Heis3 := ⟨fun n a => ⟨n • a.vec⟩⟩
private instance : SMul ℚ Heis3 := ⟨fun r a => ⟨r • a.vec⟩⟩

@[simp] private lemma heis_add_vec (a b : Heis3) : (a + b).vec = a.vec + b.vec := rfl
@[simp] private lemma heis_zero_vec : (0 : Heis3).vec = 0 := rfl
@[simp] private lemma heis_neg_vec (a : Heis3) : (-a).vec = -a.vec := rfl
@[simp] private lemma heis_sub_vec (a b : Heis3) : (a - b).vec = a.vec - b.vec := rfl
@[simp] private lemma heis_nsmul_vec (n : ℕ) (a : Heis3) : (n • a).vec = n • a.vec := rfl
@[simp] private lemma heis_zsmul_vec (n : ℤ) (a : Heis3) : (n • a).vec = n • a.vec := rfl
@[simp] private lemma heis_smul_vec (r : ℚ) (a : Heis3) : (r • a).vec = r • a.vec := rfl

private instance : AddCommGroup Heis3 :=
  Function.Injective.addCommGroup Heis3.vec (fun _ _ h => heis_ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance : Module ℚ Heis3 :=
  Function.Injective.module ℚ { toFun := Heis3.vec, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => heis_ext h) (fun _ _ => rfl)

private instance : Bracket Heis3 Heis3 where
  bracket a b := ⟨![0, 0, a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0]⟩

private instance : LieRing Heis3 where
  add_lie a b c := by apply heis_ext; ext i; fin_cases i <;> (simp [Bracket.bracket]; try ring)
  lie_add a b c := by apply heis_ext; ext i; fin_cases i <;> (simp [Bracket.bracket]; try ring)
  lie_self a := by apply heis_ext; ext i; fin_cases i <;> (simp [Bracket.bracket]; try ring)
  leibniz_lie a b c := by apply heis_ext; ext i; fin_cases i <;> simp [Bracket.bracket]

private instance : LieAlgebra ℚ Heis3 where
  lie_smul r a b := by apply heis_ext; ext i; fin_cases i <;> (simp [Bracket.bracket]; try ring)

private def hBasis (i : Fin 3) : Heis3 := ⟨Pi.single i 1⟩

private lemma heis_mem_center_iff (x : Heis3) :
    x ∈ LieAlgebra.center ℚ Heis3 ↔ x.vec 0 = 0 ∧ x.vec 1 = 0 := by
  rw [mem_center_iff]
  constructor
  · intro h
    have h0 := congrArg (fun w : Heis3 => w.vec 2) (h (hBasis 1))
    have h1 := congrArg (fun w : Heis3 => w.vec 2) (h (hBasis 0))
    simp [Bracket.bracket, hBasis] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨hx0, hx1⟩ y
    apply congrArg Heis3.mk
    ext i; fin_cases i <;> simp [hx0, hx1]

private lemma heis_bracket_eq (a b : Heis3) :
    ⁅a, b⁆ = (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) • hBasis 2 := by
  apply heis_ext; ext i; fin_cases i <;> simp [Bracket.bracket, hBasis]

private lemma part5_heisenberg_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L),
      let Z := LieAlgebra.center ℚ L
      let ι : Z →ₗ⁅ℚ,L⁆ L := LieSubmodule.incl Z
      let π : L →ₗ⁅ℚ,L⁆ L ⧸ Z := LieSubmodule.Quotient.mk' Z
      Z ≠ ⊥ ∧
      Nontrivial (H1 ℚ L Z) ∧
      Nontrivial (H2 ℚ L Z) ∧
      ∃ (δ0 : Z0 ℚ L (L ⧸ Z) →ₗ[ℚ] H1 ℚ L Z)
        (ι1 : H1 ℚ L Z →ₗ[ℚ] H1 ℚ L L)
        (π1 : H1 ℚ L L →ₗ[ℚ] H1 ℚ L (L ⧸ Z))
        (δ1 : H1 ℚ L (L ⧸ Z) →ₗ[ℚ] H2 ℚ L Z),
        (∀ (f : Z1 ℚ L Z) (hf : cochainMap1 ι f.1 ∈ Z1 ℚ L L),
          ι1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 ι f.1, hf⟩) ∧
        (∀ (f : Z1 ℚ L L) (hf : cochainMap1 π f.1 ∈ Z1 ℚ L (L ⧸ Z)),
          π1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 π f.1, hf⟩) ∧
        Function.Bijective δ0 ∧
        ι1 = 0 ∧
        δ1 = 0 ∧
        Function.Bijective π1 := by
  refine ⟨Heis3, inferInstance, inferInstance, ?_⟩
  let Z := LieAlgebra.center ℚ Heis3
  let ι : Z →ₗ⁅ℚ,Heis3⁆ Heis3 := LieSubmodule.incl Z
  let π : Heis3 →ₗ⁅ℚ,Heis3⁆ Heis3 ⧸ Z := LieSubmodule.Quotient.mk' Z
  have hz2 : hBasis 2 ∈ Z := (heis_mem_center_iff (hBasis 2)).mpr ⟨rfl, rfl⟩
  have hZ_ne : Z ≠ ⊥ := by
    intro h
    have h2 : hBasis 2 ∈ (⊥ : LieIdeal ℚ Heis3) := h ▸ hz2
    rw [LieSubmodule.mem_bot] at h2
    have := congrArg (fun w : Heis3 => w.vec 2) h2
    simp [hBasis] at this
  have hZ1_mem : ∀ (φ : Heis3 →ₗ[ℚ] ℚ), φ (hBasis 2) = 0 →
      ({ toFun := fun x => (φ x) • (⟨hBasis 2, hz2⟩ : Z),
         map_add' := fun _ _ => by simp [add_smul],
         map_smul' := fun _ _ => by simp [smul_smul] } : oneCochain ℚ Heis3 Z) ∈ Z1 ℚ Heis3 Z := by
    intro φ hφ2
    rw [Z1, LinearMap.mem_ker]
    apply Subtype.ext; apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    change d₁₂ ℚ Heis3 Z _ a b = 0
    rw [(part1_center_trivial ℚ Heis3).2.2.2 _ a b]
    simp only [neg_eq_zero, LinearMap.coe_mk, AddHom.coe_mk]
    rw [heis_bracket_eq a b, map_smul, hφ2, smul_zero, zero_smul]
  have hH1_nontriv : Nontrivial (H1 ℚ Heis3 Z) := by
    let φ0 : Heis3 →ₗ[ℚ] ℚ :=
      { toFun := fun x => x.vec 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hφ0 : φ0 (hBasis 2) = 0 := rfl
    let f0 : Z1 ℚ Heis3 Z := ⟨_, hZ1_mem φ0 hφ0⟩
    refine ⟨⟨Submodule.Quotient.mk f0, 0, ?_⟩⟩
    intro h
    rw [Submodule.Quotient.mk_eq_zero, (part1_center_trivial ℚ Heis3).2.2.1] at h
    have hf0 := congrArg (fun w : oneCochain ℚ Heis3 Z => (w (hBasis 0)).1.vec 2)
      (Iff.mp (Submodule.mem_bot _) (Submodule.mem_comap.mp h))
    simp [f0, φ0, hBasis] at hf0
  have hH2_nontriv : Nontrivial (H2 ℚ Heis3 Z) := by
    let c0 : twoCochain ℚ Heis3 Z :=
      ⟨{ toFun := fun a =>
          { toFun := fun b => (a.vec 0 * b.vec 2 - a.vec 2 * b.vec 0) • (⟨hBasis 2, hz2⟩ : Z),
            map_add' := fun x y => Subtype.ext (heis_ext (funext fun i => by
              change (a.vec 0 * (x.vec 2 + y.vec 2) - a.vec 2 * (x.vec 0 + y.vec 0)) * (hBasis 2).vec i =
                (a.vec 0 * x.vec 2 - a.vec 2 * x.vec 0) * (hBasis 2).vec i +
                (a.vec 0 * y.vec 2 - a.vec 2 * y.vec 0) * (hBasis 2).vec i
              ring)),
            map_smul' := fun r x => Subtype.ext (heis_ext (funext fun i => by
              change (a.vec 0 * (r * x.vec 2) - a.vec 2 * (r * x.vec 0)) * (hBasis 2).vec i =
                r * ((a.vec 0 * x.vec 2 - a.vec 2 * x.vec 0) * (hBasis 2).vec i)
              ring)) },
          map_add' := fun x y => LinearMap.ext fun b => Subtype.ext (heis_ext (funext fun i => by
            change ((x.vec 0 + y.vec 0) * b.vec 2 - (x.vec 2 + y.vec 2) * b.vec 0) * (hBasis 2).vec i =
              (x.vec 0 * b.vec 2 - x.vec 2 * b.vec 0) * (hBasis 2).vec i +
              (y.vec 0 * b.vec 2 - y.vec 2 * b.vec 0) * (hBasis 2).vec i
            ring)),
          map_smul' := fun r x => LinearMap.ext fun y => Subtype.ext (heis_ext (funext fun i => by
            change ((r * x.vec 0) * y.vec 2 - (r * x.vec 2) * y.vec 0) * (hBasis 2).vec i =
              r * ((x.vec 0 * y.vec 2 - x.vec 2 * y.vec 0) * (hBasis 2).vec i)
            ring)) },
        fun a => Subtype.ext (heis_ext (funext fun i => by
          change (a.vec 0 * a.vec 2 - a.vec 2 * a.vec 0) * (hBasis 2).vec i = 0
          ring))⟩
    have hc0_cyc : c0 ∈ twoCocycle ℚ Heis3 Z := by
      change d₂₃ _ _ _ _ = 0
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b; apply LinearMap.ext; intro c; apply Subtype.ext; apply heis_ext; ext i
      have : LieModule.IsTrivial Heis3 Z := center_isTrivial ℚ Heis3
      simp only [d₂₃_apply, trivial_lie_zero Heis3 _, sub_self, add_zero, zero_sub, LinearMap.zero_apply]
      change -((⁅a, b⁆.vec 0 * c.vec 2 - ⁅a, b⁆.vec 2 * c.vec 0) * (hBasis 2).vec i) +
        ((⁅a, c⁆.vec 0 * b.vec 2 - ⁅a, c⁆.vec 2 * b.vec 0) * (hBasis 2).vec i) -
        ((⁅b, c⁆.vec 0 * a.vec 2 - ⁅b, c⁆.vec 2 * a.vec 0) * (hBasis 2).vec i) = 0
      fin_cases i <;> (simp [Bracket.bracket, hBasis]; try ring)
    have hc0_Z2 : twoCochainToAlt ℚ Heis3 Z c0 ∈ Z2 ℚ Heis3 Z := ⟨c0, hc0_cyc, rfl⟩
    refine ⟨⟨Submodule.Quotient.mk ⟨twoCochainToAlt ℚ Heis3 Z c0, hc0_Z2⟩, 0, ?_⟩⟩
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    rcases h with ⟨_, ⟨f, rfl⟩, hf⟩
    have hf02 := congrArg (fun w : Heis3 [⋀^Fin 2]→ₗ[ℚ] Z => (w ![hBasis 0, hBasis 2]).1.vec 2) hf
    have hd_val : (twoCochainToAlt ℚ Heis3 Z (d₁₂ ℚ Heis3 Z f) ![hBasis 0, hBasis 2]).1.vec 2 = 0 := by
      change (d₁₂ ℚ Heis3 Z f (hBasis 0) (hBasis 2)).1.vec 2 = 0
      rw [(part1_center_trivial ℚ Heis3).2.2.2]
      have hbr : ⁅hBasis 0, hBasis 2⁆ = 0 := by
        apply congrArg Heis3.mk
        ext i; fin_cases i <;> simp [hBasis]
      rw [hbr, map_zero, neg_zero]
      rfl
    rw [hd_val] at hf02
    change 0 = ((hBasis 0).vec 0 * (hBasis 2).vec 2 - (hBasis 0).vec 2 * (hBasis 2).vec 0) * (hBasis 2).vec 2 at hf02
    simp [hBasis] at hf02

  obtain ⟨ι0, π0, δ0, ι1, π1, δ1, ι2, _, _, hδ0_char, hι1_char, hπ1_char, hδ1_char, _,
    _, _, hδ0_inj, hr_δ0_k_ι1, _, _, _, _, hbij2⟩ := buildLES ℚ Heis3
  have hδ0_surj : Function.Surjective δ0 := by
    rintro ⟨f, hf⟩
    have hf2 : f (hBasis 2) = 0 := by
      have hd := (part1_center_trivial ℚ Heis3).2.2.2 f (hBasis 0) (hBasis 1)
      have hker := congrArg (fun c : twoCochain ℚ Heis3 Z => c (hBasis 0) (hBasis 1))
        (LinearMap.mem_ker.mp hf)
      rw [hker] at hd
      have hbr : ⁅hBasis 0, hBasis 1⁆ = hBasis 2 := by
        apply congrArg Heis3.mk
        ext i; fin_cases i <;> simp [hBasis]
      rw [hbr] at hd
      exact neg_eq_zero.mp hd.symm
    let c0 : ℚ := (f (hBasis 0)).1.vec 2
    let c1 : ℚ := (f (hBasis 1)).1.vec 2
    let x : Heis3 := (-c1) • hBasis 0 + c0 • hBasis 1
    have hq_inv : π x ∈ Z0 ℚ Heis3 (Heis3 ⧸ Z) := by
      rw [Z0, LinearMap.mem_ker]
      ext y
      change ⁅y, π x⁆ = 0
      rw [← π.map_lie]
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr (by
        rw [heis_bracket_eq]
        exact Z.smul_mem _ hz2)
    refine ⟨⟨π x, hq_inv⟩, ?_⟩
    apply hδ0_char ⟨π x, hq_inv⟩ x ⟨f, hf⟩ rfl
    apply LinearMap.ext; intro y; apply heis_ext; ext i
    change (ι (f y)).vec i = ⁅y, x⁆.vec i
    have hy_decomp : y = y.vec 0 • hBasis 0 + y.vec 1 • hBasis 1 + y.vec 2 • hBasis 2 := by
      apply congrArg Heis3.mk
      ext j; fin_cases j <;> simp [hBasis]
    have hfy : f y = y.vec 0 • f (hBasis 0) + y.vec 1 • f (hBasis 1) := by
      conv_lhs => rw [hy_decomp]
      simp only [map_add, map_smul, hf2, smul_zero, add_zero]
    have hfy_vec : (ι (f y)).vec i =
        y.vec 0 * (f (hBasis 0)).1.vec i + y.vec 1 * (f (hBasis 1)).1.vec i := by
      change (f y).1.vec i = _
      rw [hfy]
      rfl
    have hz_0 : ∀ z : Z, z.1.vec 0 = 0 ∧ z.1.vec 1 = 0 := fun z =>
      (heis_mem_center_iff z.1).mp z.2
    rw [hfy_vec, heis_bracket_eq y x]
    fin_cases i
    · dsimp
      rw [(hz_0 (f (hBasis 0))).1, (hz_0 (f (hBasis 1))).1]
      simp [hBasis]
    · dsimp
      rw [(hz_0 (f (hBasis 0))).2, (hz_0 (f (hBasis 1))).2]
      simp [hBasis]
    · dsimp
      conv_rhs =>
        simp only [x, hBasis, heis_smul_vec, heis_add_vec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        norm_num
  have hδ0_bij : Function.Bijective δ0 := ⟨hδ0_inj, hδ0_surj⟩
  have hδ1_zero : δ1 = 0 := by
    apply LinearMap.ext; intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := (part2_ses_cochains ℚ Heis3).2.2.2.2.1 f.1
    have hdg_mem : ∀ a b : Heis3, d₁₂ ℚ Heis3 Heis3 g a b ∈ Z := by
      intro a b
      rw [← LieSubmodule.Quotient.mk_eq_zero']
      change (cochainMap2 π (d₁₂ ℚ Heis3 Heis3 g)) a b = 0
      rw [← LinearMap.comp_apply (cochainMap2 π), cochainMap2_comp_d₁₂, LinearMap.comp_apply, hg,
        LinearMap.mem_ker.mp f.2]
      rfl
    let c : twoCochain ℚ Heis3 Z :=
      ⟨{ toFun := fun a =>
          { toFun := fun b => ⟨d₁₂ ℚ Heis3 Heis3 g a b, hdg_mem a b⟩,
            map_add' := fun u v => Subtype.ext ((d₁₂ ℚ Heis3 Heis3 g a).map_add u v),
            map_smul' := fun r u => Subtype.ext ((d₁₂ ℚ Heis3 Heis3 g a).map_smul r u) },
          map_add' := fun u v => LinearMap.ext fun b => Subtype.ext (congrArg (fun w : Heis3 →ₗ[ℚ] Heis3 => w b)
            ((d₁₂ ℚ Heis3 Heis3 g).1.map_add u v)),
          map_smul' := fun r u => LinearMap.ext fun b => Subtype.ext (by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul]; rfl) },
        fun a => Subtype.ext (twoCochain_alt _ a)⟩
    have hc_cyc : twoCochainToAlt ℚ Heis3 Z c ∈ Z2 ℚ Heis3 Z := by
      refine ⟨c, ?_, rfl⟩
      change d₂₃ _ _ _ _ = 0
      apply LinearMap.ext; intro p
      apply LinearMap.ext; intro r; apply LinearMap.ext; intro s
      apply Subtype.coe_injective
      change ι (d₂₃ ℚ Heis3 Z c p r s) = 0
      rw [map_d₂₃]
      have hco : cochainMap2 ι c = d₁₂ ℚ Heis3 Heis3 g := by ext a b; rfl
      rw [hco]
      exact congrArg (fun w : oneCochain ℚ Heis3 Heis3 →ₗ[ℚ] Heis3 →ₗ[ℚ] Heis3 →ₗ[ℚ] Heis3 →ₗ[ℚ] Heis3 =>
        w g p r s) (d₂₃_comp_d₁₂ ℚ Heis3 Heis3)
    have hco : cochainMap2 ι c = d₁₂ ℚ Heis3 Heis3 g := by ext a b; rfl
    rw [hδ1_char f g c hc_cyc hg hco]
    change Submodule.Quotient.mk ⟨twoCochainToAlt ℚ Heis3 Z c, hc_cyc⟩ = (0 : H2 ℚ Heis3 Z)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    let α : ℚ := (d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 1)).vec 2
    let h : oneCochain ℚ Heis3 Z :=
      { toFun := fun x => (-α * x.vec 2) • (⟨hBasis 2, hz2⟩ : Z)
        map_add' := fun _ _ => by apply Subtype.ext; apply heis_ext; ext i; simp [mul_add, add_smul]
        map_smul' := fun r x => by apply Subtype.ext; apply heis_ext; ext i; simp; ring }
    refine ⟨d₁₂ ℚ Heis3 Z h, ⟨h, rfl⟩, ?_⟩
    have hc_eq : c = d₁₂ ℚ Heis3 Z h := by
      apply Subtype.ext; apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      apply Subtype.ext; apply heis_ext; ext i
      have ha_decomp : a = a.vec 0 • hBasis 0 + a.vec 1 • hBasis 1 + a.vec 2 • hBasis 2 := by
        apply congrArg Heis3.mk; ext j; fin_cases j <;> simp [hBasis]
      have hb_decomp : b = b.vec 0 • hBasis 0 + b.vec 1 • hBasis 1 + b.vec 2 • hBasis 2 := by
        apply congrArg Heis3.mk; ext j; fin_cases j <;> simp [hBasis]
      have h02_z : d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 2) = 0 := by
        have hg0 : g (hBasis 2) ∈ Z := by
          rw [← LieSubmodule.Quotient.mk_eq_zero']
          change π (g (hBasis 2)) = 0
          have hpg2 := congrArg (fun w : oneCochain ℚ Heis3 (Heis3 ⧸ Z) => w (hBasis 2)) hg
          change π (g (hBasis 2)) = f.1 (hBasis 2) at hpg2
          have hf2_0 : f.1 (hBasis 2) = 0 := by
            have hker := congrArg (fun c : twoCochain ℚ Heis3 (Heis3 ⧸ Z) => c (hBasis 0) (hBasis 1))
              (LinearMap.mem_ker.mp f.2)
            have hbr : ⁅hBasis 0, hBasis 1⁆ = hBasis 2 := by
              apply congrArg Heis3.mk; ext j; fin_cases j <;> simp [hBasis]
            simp only [d₁₂_apply_apply, hbr] at hker
            have hl1 : ⁅hBasis 0, f.1 (hBasis 1)⁆ = 0 := by
              obtain ⟨u, hu⟩ := lie_quot_mk_surjective Z (f.1 (hBasis 1))
              rw [← hu, ← π.map_lie, heis_bracket_eq]
              exact (LieSubmodule.Quotient.mk_eq_zero').mpr (Z.smul_mem _ hz2)
            have hl2 : ⁅hBasis 1, f.1 (hBasis 0)⁆ = 0 := by
              obtain ⟨u, hu⟩ := lie_quot_mk_surjective Z (f.1 (hBasis 0))
              rw [← hu, ← π.map_lie, heis_bracket_eq]
              exact (LieSubmodule.Quotient.mk_eq_zero').mpr (Z.smul_mem _ hz2)
            rw [hl1, hl2, sub_self, zero_sub] at hker
            change -f.1 (hBasis 2) = 0 at hker
            exact neg_eq_zero.mp hker
          rw [hpg2, hf2_0]
        simp only [d₁₂_apply_apply]
        have hbr02 : ⁅hBasis 0, hBasis 2⁆ = 0 := by
          apply congrArg Heis3.mk; ext j; fin_cases j <;> simp [hBasis]
        have hl1 : ⁅hBasis 0, g (hBasis 2)⁆ = 0 := (mem_center_iff _).mp hg0 (hBasis 0)
        have hl2 : ⁅hBasis 2, g (hBasis 0)⁆ = 0 := by
          rw [← lie_skew, (mem_center_iff _).mp hz2 _, neg_zero]
        rw [hl1, hl2, hbr02, map_zero, sub_zero, sub_zero]
      have h12_z : d₁₂ ℚ Heis3 Heis3 g (hBasis 1) (hBasis 2) = 0 := by
        have hg0 : g (hBasis 2) ∈ Z := by
          rw [← LieSubmodule.Quotient.mk_eq_zero']
          change π (g (hBasis 2)) = 0
          have hpg2 := congrArg (fun w : oneCochain ℚ Heis3 (Heis3 ⧸ Z) => w (hBasis 2)) hg
          change π (g (hBasis 2)) = f.1 (hBasis 2) at hpg2
          have hf2_0 : f.1 (hBasis 2) = 0 := by
            have hker := congrArg (fun c : twoCochain ℚ Heis3 (Heis3 ⧸ Z) => c (hBasis 0) (hBasis 1))
              (LinearMap.mem_ker.mp f.2)
            have hbr : ⁅hBasis 0, hBasis 1⁆ = hBasis 2 := by
              apply congrArg Heis3.mk; ext j; fin_cases j <;> simp [hBasis]
            simp only [d₁₂_apply_apply, hbr] at hker
            have hl1 : ⁅hBasis 0, f.1 (hBasis 1)⁆ = 0 := by
              obtain ⟨u, hu⟩ := lie_quot_mk_surjective Z (f.1 (hBasis 1))
              rw [← hu, ← π.map_lie, heis_bracket_eq]
              exact (LieSubmodule.Quotient.mk_eq_zero').mpr (Z.smul_mem _ hz2)
            have hl2 : ⁅hBasis 1, f.1 (hBasis 0)⁆ = 0 := by
              obtain ⟨u, hu⟩ := lie_quot_mk_surjective Z (f.1 (hBasis 0))
              rw [← hu, ← π.map_lie, heis_bracket_eq]
              exact (LieSubmodule.Quotient.mk_eq_zero').mpr (Z.smul_mem _ hz2)
            rw [hl1, hl2, sub_self, zero_sub] at hker
            change -f.1 (hBasis 2) = 0 at hker
            exact neg_eq_zero.mp hker
          rw [hpg2, hf2_0]
        simp only [d₁₂_apply_apply]
        have hbr12 : ⁅hBasis 1, hBasis 2⁆ = 0 := by
          apply congrArg Heis3.mk; ext j; fin_cases j <;> simp [hBasis]
        have hl1 : ⁅hBasis 1, g (hBasis 2)⁆ = 0 := (mem_center_iff _).mp hg0 (hBasis 1)
        have hl2 : ⁅hBasis 2, g (hBasis 1)⁆ = 0 := by
          rw [← lie_skew, (mem_center_iff _).mp hz2 _, neg_zero]
        rw [hl1, hl2, hbr12, map_zero, sub_zero, sub_zero]
      have h_lhs : (c.1 a b).1.vec i = (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) *
          (d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 1)).vec i := by
        change (d₁₂ ℚ Heis3 Heis3 g a b).vec i = _
        conv_lhs => rw [ha_decomp, hb_decomp]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          twoCochain_alt (d₁₂ ℚ Heis3 Heis3 g), h02_z, h12_z, smul_zero, add_zero, zero_add]
        have h20 : d₁₂ ℚ Heis3 Heis3 g (hBasis 2) (hBasis 0) = 0 := by
          rw [← twoCochain_skew, h02_z, neg_zero]
        have h21 : d₁₂ ℚ Heis3 Heis3 g (hBasis 2) (hBasis 1) = 0 := by
          rw [← twoCochain_skew, h12_z, neg_zero]
        have h10 : d₁₂ ℚ Heis3 Heis3 g (hBasis 1) (hBasis 0) = -d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 1) := by
          rw [← twoCochain_skew]
        rw [h20, h21, h10]
        simp only [smul_neg, heis_add_vec, heis_smul_vec, heis_neg_vec, heis_zero_vec,
          Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
        ring
      have h_rhs : ((d₁₂ ℚ Heis3 Z h).1 a b).1.vec i = (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) *
          (α * (hBasis 2).vec i) := by
        change (d₁₂ ℚ Heis3 Z h a b).1.vec i = _
        rw [(part1_center_trivial ℚ Heis3).2.2.2 h a b]
        rw [heis_bracket_eq a b, map_smul]
        change (-((a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) • h (hBasis 2))).1.vec i = _
        simp [h, hBasis]
      change (c.1 a b).1.vec i = ((d₁₂ ℚ Heis3 Z h).1 a b).1.vec i
      rw [h_lhs, h_rhs]
      have hmem01 := hdg_mem (hBasis 0) (hBasis 1)
      have hz01 := (heis_mem_center_iff _).mp hmem01
      fin_cases i
      · change (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) * (d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 1)).vec 0 =
          (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) * (α * (hBasis 2).vec 0)
        rw [hz01.1]; simp [hBasis]
      · change (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) * (d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 1)).vec 1 =
          (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) * (α * (hBasis 2).vec 1)
        rw [hz01.2]; simp [hBasis]
      · change (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) * (d₁₂ ℚ Heis3 Heis3 g (hBasis 0) (hBasis 1)).vec 2 =
          (a.vec 0 * b.vec 1 - a.vec 1 * b.vec 0) * (α * (hBasis 2).vec 2)
        simp [α, hBasis]
    exact congrArg (twoCochainToAlt ℚ Heis3 Z) hc_eq.symm
  have hι1_zero : ι1 = 0 := by
    apply LinearMap.ext; intro y
    rcases hδ0_surj y with ⟨q, rfl⟩
    have hq_mem : δ0 q ∈ LinearMap.range δ0 := ⟨q, rfl⟩
    rw [hr_δ0_k_ι1, LinearMap.mem_ker] at hq_mem
    exact hq_mem
  have hπ1_bij : Function.Bijective π1 := hbij2.mpr ⟨hι1_zero, hδ1_zero⟩
  refine ⟨hZ_ne, hH1_nontriv, hH2_nontriv,
    δ0, ι1, π1, δ1, hι1_char, hπ1_char, hδ0_bij, hι1_zero, hδ1_zero, hπ1_bij⟩

end OMA.S_mo_144260

open OMA.S_mo_144260

theorem OMA.solution : type_of% @OMA.S_mo_144260.main := by
  refine ⟨part1_center_trivial, part2_ses_cochains, buildLES, part4_centerless, part4_perfect,
    part5_heisenberg_witness⟩
