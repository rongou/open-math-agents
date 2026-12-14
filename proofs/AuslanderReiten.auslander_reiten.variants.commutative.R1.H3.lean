import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_commutative_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/AuslanderReiten.auslander_reiten.variants.commutative.R1.H3.lean (via LTS Wiki)
/-
# Auslander–Reiten for modules free on the punctured spectrum at depth at least two

This revision replaces the transposed presentation and matrix kernel calculation
with a pairing on the two minimal covers, and splits free kernels by finite-free Ext.

This proof generalizes the local calculation in @aliuyar1234's Apache-2.0
normal-domain formalization (lefttosolve2/open-math-agents, commit
e996a6e54afe31115a2c086717d14cce84651850). The homological input is Kimura,
arXiv:2304.03956, Proposition 2.8. The public theorem
`CommutativeARC.free_of_residue_ext_vanishing` assumes only vanishing of the
two lowest residue-field Ext groups and punctured freeness, besides the two
usual Auslander–Reiten vanishings. It applies to every Noetherian local ring,
in every universe, including rings with zero divisors.
-/

universe u

open CategoryTheory CategoryTheory.Abelian

namespace CommutativeARC

variable {R : Type u} [CommRing R]

private theorem extends_of_ext_one (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    (N : ModuleCat.{u} R) (h : Subsingleton (Ext S.X₃ N 1)) (a : S.X₁ ⟶ N) :
    ∃ b : S.X₂ ⟶ N, CategoryStruct.comp S.f b = a := by
  obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hs N (Ext.mk₀ a)
    (show 1 + 0 = 1 by rfl) (Subsingleton.eq_zero _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective S.X₂ N).surjective v
  rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hv
  exact ⟨b, hv⟩

private theorem ext_one_of_extends (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R)
    (h : ∀ a : S.X₁ ⟶ N, ∃ b : S.X₂ ⟶ N, CategoryStruct.comp S.f b = a) : Subsingleton (Ext S.X₃ N 1) := by
  have := Ext.subsingleton_of_projective S.X₂ N 0
  suffices hz : ∀ x : Ext S.X₃ N 1, x = 0 from ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hs N x (Subsingleton.eq_zero _) (add_zero 1)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective S.X₁ N).surjective z
  obtain ⟨b, rfl⟩ := h a
  rw [← Ext.mk₀_comp_mk₀]
  exact hs.extClass_comp_assoc _

private theorem shift_down (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext S.X₃ N (n+2))) : Subsingleton (Ext S.X₁ N (n+1)) := by
  have := Ext.subsingleton_of_projective S.X₂ N n
  have hz (x : Ext S.X₁ N (n+1)) : x = 0 := by
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hs N x (show 1+(n+1)=n+2 by omega)
      (Subsingleton.eq_zero _)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem shift_up (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext S.X₁ N (n+1))) : Subsingleton (Ext S.X₃ N (n+2)) := by
  have := Ext.subsingleton_of_projective S.X₂ N (n+1)
  have hz (x : Ext S.X₃ N (n+2)) : x = 0 := by
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₃ hs N x (Subsingleton.eq_zero _)
      (show 1+(n+1)=n+2 by omega)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem ext_finite_free (X P : ModuleCat.{u} R) [Module.Free R P] [Module.Finite R P]
    (n : ℕ) (h : Subsingleton (Ext X (ModuleCat.of R R) n)) : Subsingleton (Ext X P n) := by
  classical
  let I := Module.Free.ChooseBasisIndex R P
  let : Fintype I := Module.Free.ChooseBasisIndex.fintype R P
  let B := Module.Free.chooseBasis R P
  let Z := ModuleCat.of R R
  let π (i : I) : P ⟶ Z := ModuleCat.ofHom (B.coord i)
  let ι (i : I) : Z ⟶ P := ModuleCat.ofHom (LinearMap.toSpanSingleton R P (B i))
  have total : ∑ i, CategoryStruct.comp (π i) (ι i) = 𝟙 P := by
    apply ModuleCat.homAddEquiv.injective
    rw [map_sum]
    ext x
    rw [LinearMap.sum_apply]
    exact B.sum_repr x
  have hz (e : Ext X P n) : e = 0 := by
    rw [← e.comp_mk₀_id, ← total, Ext.mk₀_sum, Ext.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
    simp [Subsingleton.eq_zero (e.comp (Ext.mk₀ (π i)) (add_zero n))]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Positive self extensions vanish for the kernel of a finite free cover when the
corresponding self and ring extensions vanish for its cokernel. -/
theorem syzygy_self_ext (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Module.Free R S.X₂] [Module.Finite R S.X₂] (n : ℕ)
    (hr : Subsingleton (Ext S.X₃ (ModuleCat.of R R) (n+2)))
    (hm : Subsingleton (Ext S.X₃ S.X₃ (n+1))) : Subsingleton (Ext S.X₁ S.X₁ (n+1)) := by
  have := ext_finite_free S.X₃ S.X₂ _ hr
  apply shift_down S hs S.X₁ n
  have hz (a : Ext S.X₃ S.X₁ (n+2)) : a = 0 := by
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ S.X₃ hs a (Subsingleton.eq_zero _)
      (show (n+1)+1=n+2 by rfl)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

open IsLocalRing

private abbrev Punctured (R : Type u) [CommRing R] [IsLocalRing R] :=
  {p : PrimeSpectrum R // p.asIdeal ≠ maximalIdeal R}

private noncomputable def diagonal [IsLocalRing R] (K : ModuleCat.{u} R) :=
  LinearMap.pi fun p : Punctured R => LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K

/-- A module with zero socle embeds into the product of its stalks away from the
closed point, even if the module is infinitely generated. -/
private theorem diagonal_injective [IsNoetherianRing R] [IsLocalRing R] (K : ModuleCat.{u} R)
    (hk : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) K 0)) :
    Function.Injective (diagonal K) := by
  have h0 := Ext.addEquiv₀.subsingleton_congr.mp hk
  have : Subsingleton ((ResidueField R) →ₗ[R] K) :=
    (ModuleCat.homAddEquiv (M := ModuleCat.of R (ResidueField R)) (N := K)).symm.subsingleton
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  by_contra hn
  obtain ⟨p, hp, hzp⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R z hn
  have hpm : p ≠ maximalIdeal R := by
    rintro rfl
    obtain ⟨_, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp hp
    change ResidueField R →ₗ[R] K at f
    rw [Subsingleton.eq_zero f] at hf
    have e : (1 : ResidueField R) = 0 := @hf (1 : ResidueField R) 0 rfl
    exact (one_ne_zero : (1 : ResidueField R) ≠ 0) e
  let q : Punctured R := ⟨⟨p, hp.isPrime⟩, hpm⟩
  have zero := congrFun (LinearMap.mem_ker.mp hz) q
  obtain ⟨r, hr, h⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp zero
  exact hr (hzp (Submodule.mem_colon_singleton.mpr h))

private theorem localized_kernel_retract [IsNoetherianRing R] (U : Submonoid R)
    {P M : ModuleCat.{u} R} [Module.Free R P] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (hp : Module.Projective (Localization U) (LocalizedModule U M)) :
    Module.Projective (Localization U) (LocalizedModule U (LinearMap.ker f)) ∧
    ∃ r : LocalizedModule U P →ₗ[Localization U] LocalizedModule U (LinearMap.ker f),
      r.comp (LocalizedModule.map U (LinearMap.ker f).subtype) = LinearMap.id := by
  let i := (LinearMap.ker f).subtype
  let g := LocalizedModule.map U i
  let q := LocalizedModule.map U f
  have ex : Function.Exact g q := LocalizedModule.map_exact U _ _ f.exact_subtype_ker_map
  let T := ModuleCat.shortComplexOfCompEqZero g q ex.linearMap_comp_eq_zero
  have ht := ModuleCat.shortComplex_shortExact T ex
    (LocalizedModule.map_injective U i (LinearMap.ker f).subtype_injective)
    (LocalizedModule.map_surjective U f hf)
  let split := ht.splittingOfProjective
  have : Module.Free (Localization U) (LocalizedModule U P) :=
    Module.free_of_isLocalizedModule (Rₛ := Localization U) U (LocalizedModule.mkLinearMap U P)
  have : Projective T.X₁ := (Retract.mk T.f split.r split.f_r).projective
  exact ⟨ModuleCat.projective_of_module_projective T.X₁, split.r.hom,
    congrArg ModuleCat.Hom.hom split.f_r⟩

/-- Ext into a product of modules over localizations vanishes when the source
becomes projective in each of those localizations. -/
theorem ext_into_local_product [IsNoetherianRing R] {J : Type u}
    (U : J → Submonoid R) (L : J → ModuleCat.{u} R)
    (units : ∀ j (s : U j), IsUnit (algebraMap R (Module.End R (L j)) s))
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hm : ∀ j, Module.Projective (Localization (U j)) (LocalizedModule (U j) M)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R ((j : J) → L j)) (n+1)) := by
  induction n generalizing M
  all_goals
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    let F := ModuleCat.of R P
    let S := f.shortComplexKer
    have hs := LinearMap.shortExact_shortComplexKer hf
    have dec (j : J) := localized_kernel_retract (P := F) (M := M) (U j) f hf (hm j)
  case zero =>
    apply ext_one_of_extends S hs
    intro a
    choose r hr using fun j => (dec j).2
    let b (j : J) := IsLocalizedModule.lift (U j) (LocalizedModule.mkLinearMap (U j) (LinearMap.ker f))
      ((LinearMap.proj j).comp a.hom) (units j)
    refine ⟨ModuleCat.ofHom (LinearMap.pi fun j => (b j).comp (((r j).restrictScalars R).comp
      (LocalizedModule.mkLinearMap (U j) P))), ?_⟩
    apply ModuleCat.hom_ext
    ext x j
    let z := LocalizedModule.mkLinearMap (U j) (LinearMap.ker f) x
    have e := LinearMap.congr_fun (hr j) z
    simp only [LinearMap.comp_apply, z, LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk,
      LinearMap.id_apply] at e
    change b j (r j (LocalizedModule.mk (f.ker.subtype x) 1)) = _
    rw [e]
    exact IsLocalizedModule.lift_apply ..
  case succ =>
    apply shift_up S hs
    apply_assumption
    exact fun j => (dec j).1


private abbrev HomObj (X Y : ModuleCat.{u} R) := ModuleCat.of R (X →ₗ[R] Y)

private theorem hom_short_exact (X : ModuleCat.{u} R)
    (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    (h : Subsingleton (Ext X S.X₁ 1)) :
    ∃ T : ShortComplex (ModuleCat.{u} R), T.ShortExact ∧
      T.X₁ = HomObj X S.X₁ ∧ T.X₂ = HomObj X S.X₂ ∧ T.X₃ = HomObj X S.X₃ := by
  let f : (X →ₗ[R] S.X₁) →ₗ[R] (X →ₗ[R] S.X₂) := LinearMap.llcomp R X S.X₁ S.X₂ S.f.hom
  let g : (X →ₗ[R] S.X₂) →ₗ[R] (X →ₗ[R] S.X₃) := LinearMap.llcomp R X S.X₂ S.X₃ S.g.hom
  have ex : Function.Exact f g := by
    intro b
    constructor
    · intro hb
      have hh : (Ext.mk₀ (ModuleCat.ofHom b)).comp (Ext.mk₀ S.g) (add_zero 0) = 0 := by
        rw [Ext.mk₀_comp_mk₀]
        convert Ext.mk₀_zero X S.X₃ using 2
        exact ModuleCat.hom_ext hb
      obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₂ X hs _ hh
      obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective X S.X₁).surjective a
      rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at ha
      exact ⟨a.hom, congrArg ModuleCat.Hom.hom ha⟩
    · rintro ⟨a, rfl⟩
      ext z
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.zero) (a z)
  let T := ModuleCat.shortComplexOfCompEqZero f g ex.linearMap_comp_eq_zero
  refine ⟨T, ModuleCat.shortComplex_shortExact T ex ?_ ?_, rfl, rfl, rfl⟩
  · intro a b hab
    apply LinearMap.ext
    intro z
    exact (ModuleCat.mono_iff_injective S.f).mp hs.mono_f (LinearMap.congr_fun hab z)
  · intro c
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hs (Ext.mk₀ (ModuleCat.ofHom c)) rfl
      (Subsingleton.eq_zero _)
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective X S.X₂).surjective b
    rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hb
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩

private theorem shift_coeff (X : ModuleCat.{u} R) (S : ShortComplex (ModuleCat.{u} R))
    (hs : S.ShortExact) (n : ℕ) (mid₀ : Subsingleton (Ext X S.X₂ n))
    (mid₁ : Subsingleton (Ext X S.X₂ (n+1))) :
    Subsingleton (Ext X S.X₃ n) ↔ Subsingleton (Ext X S.X₁ (n+1)) := by
  constructor
  · intro h
    have hz (a : Ext X S.X₁ (n+1)) : a = 0 := by
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ X hs a (Subsingleton.eq_zero _) rfl
      simpa [Subsingleton.eq_zero b] using hb.symm
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  · intro h
    have hz (a : Ext X S.X₃ n) : a = 0 := by
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hs a rfl (Subsingleton.eq_zero _)
      simpa [Subsingleton.eq_zero b] using hb.symm
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private abbrev StalkProd [IsLocalRing R] (K : ModuleCat.{u} R) :=
  ModuleCat.of R ((p : Punctured R) → LocalizedModule p.1.asIdeal.primeCompl K)

private def OnPuncture [IsLocalRing R] (X : ModuleCat.{u} R) :=
  ∀ p : Punctured R, Module.Projective (Localization.AtPrime p.1.asIdeal)
    (LocalizedModule p.1.asIdeal.primeCompl X)

private theorem ext_stalk_prod [IsNoetherianRing R] [IsLocalRing R] (K X : ModuleCat.{u} R)
    [Module.Finite R X] (hx : OnPuncture X) (n : ℕ) : Subsingleton (Ext X (StalkProd K) (n+1)) :=
  ext_into_local_product (fun p : Punctured R => p.1.asIdeal.primeCompl)
    (fun p => ModuleCat.of R (LocalizedModule p.1.asIdeal.primeCompl K))
    (fun p => IsLocalizedModule.map_units (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K))
    X hx n

private theorem residue_ext_stalk_prod [IsNoetherianRing R] [IsLocalRing R] (K : ModuleCat.{u} R)
    (n : ℕ) : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (StalkProd K) n) := by
  let k := ModuleCat.of R (ResidueField R)
  have ann (p : Punctured R) : ∃ s : p.1.asIdeal.primeCompl, ∀ x : k, s.val • x = 0 := by
    have le := IsLocalRing.le_maximalIdeal p.1.isPrime.ne_top
    obtain ⟨s, hm, hp⟩ := SetLike.not_le_iff_exists.mp (lt_of_le_of_ne le p.2).not_ge
    refine ⟨⟨s, hp⟩, fun x => ?_⟩
    change residue R s * x = 0
    rw [(residue_eq_zero_iff _).mpr hm, zero_mul]
  cases n with
  | zero =>
    have hz (a : k →ₗ[R] StalkProd K) : a = 0 := by
      ext x p
      obtain ⟨s, hs⟩ := ann p
      apply IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K) s
      change (s.val • a x) p = s.val • (0 : LocalizedModule p.1.asIdeal.primeCompl K)
      rw [← a.map_smul, hs, map_zero, smul_zero]
      rfl
    have : Subsingleton (k →ₗ[R] StalkProd K) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact (Ext.addEquiv₀.trans (ModuleCat.homAddEquiv (M := k) (N := StalkProd K))).subsingleton
  | succ n =>
    apply ext_stalk_prod K k _ n
    intro p
    obtain ⟨s, hs⟩ := ann p
    have : Subsingleton (LocalizedModule p.1.asIdeal.primeCompl k) :=
      LocalizedModule.subsingleton_iff.mpr fun x => ⟨s.val, s.2, hs x⟩
    infer_instance

private theorem ext_hom_stalk_prod [IsLocalRing R] [IsNoetherianRing R] (W X K : ModuleCat.{u} R)
    [Module.Finite R W] (hw : OnPuncture W) (n : ℕ) :
    Subsingleton (Ext W (HomObj X (StalkProd K)) (n+1)) := by
  let L (p : Punctured R) := LocalizedModule p.1.asIdeal.primeCompl K
  let Y (p : Punctured R) := ModuleCat.of R (X →ₗ[R] L p)
  have units (p : Punctured R) (s : p.1.asIdeal.primeCompl) :
      IsUnit (algebraMap R (Module.End R (Y p)) s) := by
    have u := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K) s
    apply (Module.End.isUnit_iff _).mpr
    constructor
    · intro f g eq
      ext x
      exact ((Module.End.isUnit_iff _).mp u).1 (LinearMap.congr_fun eq x)
    · intro f
      refine ⟨u.unit⁻¹.val.comp f, ?_⟩
      ext x
      exact Module.End.isUnit_apply_inv_apply_of_isUnit u (f x)
  have hprod := ext_into_local_product (fun p : Punctured R => p.1.asIdeal.primeCompl) Y units W hw n
  let e : ((p : Punctured R) → X →ₗ[R] L p) ≃ₗ[R] (X →ₗ[R] StalkProd K) :=
    LinearEquiv.linearMapPi R
  let ei : ModuleCat.of R ((p : Punctured R) → Y p) ≅ HomObj X (StalkProd K) := e.toModuleIso
  exact ((Abelian.extFunctorObj W (n+1)).mapIso ei).addCommGroupIsoToAddEquiv.subsingleton_congr.mp hprod

/-- Shift a nonzero residue-field extension down to a socle element, simultaneously
shifting the extension with Hom coefficients down to degree one. -/
private theorem test_module [IsLocalRing R] [IsNoetherianRing R]
    (X W : ModuleCat.{u} R) [Module.Finite R X] [Module.Finite R W]
    (xf : OnPuncture X) (wf : OnPuncture W) (t : ℕ) (K : ModuleCat.{u} R)
    (ht : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) K t))
    (lo : ∀ i < t, Subsingleton (Ext (ModuleCat.of R (ResidueField R)) K i))
    (hx : ∀ i < t, Subsingleton (Ext X K (i+1)))
    (hw : Subsingleton (Ext W (HomObj X K) (t+1))) :
    ∃ Z : ModuleCat.{u} R, ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) Z 0) ∧
      Subsingleton (Ext W (HomObj X Z) 1) := by
  let k := ModuleCat.of R (ResidueField R)
  induction t generalizing K with
  | zero => exact ⟨K, ht, hw⟩
  | succ t ih =>
    let d := diagonal K
    let B := StalkProd K
    let K' := ModuleCat.of R (B ⧸ LinearMap.range d)
    let ex := LinearMap.exact_map_mkQ_range d
    let S := ModuleCat.shortComplexOfCompEqZero d (LinearMap.range d).mkQ ex.linearMap_comp_eq_zero
    have hs := ModuleCat.shortComplex_shortExact S ex (diagonal_injective K (lo 0 (by omega)))
      (LinearMap.range d).mkQ_surjective
    have step (i : ℕ) : Subsingleton (Ext k K' i) ↔ Subsingleton (Ext k K (i+1)) :=
      shift_coeff k S hs i (residue_ext_stalk_prod K i) (residue_ext_stalk_prod K (i+1))
    apply ih K' (mt (step t).mp ht) (fun i hi => (step i).mpr (lo (i+1) (by omega)))
    · intro i hi
      exact (shift_coeff X S hs (i+1) (ext_stalk_prod K X xf i) (ext_stalk_prod K X xf (i+1))).mpr
        (hx (i+1) (by omega))
    · obtain ⟨T, hT, h₁, h₂, h₃⟩ := hom_short_exact X S hs (hx 0 (by omega))
      have s := shift_coeff W T hT (t+1)
      rw [h₁, h₂, h₃] at s
      exact (s (ext_hom_stalk_prod W X K wf t) (ext_hom_stalk_prod W X K wf (t+1))).mpr hw

open scoped TensorProduct in
private theorem minimal_cover [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (I : Type u) (_ : Fintype I) (f : (I → R) →ₗ[R] M), Function.Surjective f ∧
      ∀ c ∈ LinearMap.ker f, ∀ i, c i ∈ maximalIdeal R := by
  classical
  have : Module.Free (ResidueField R) ((ResidueField R) ⊗[R] M) :=
    Module.Free.of_divisionRing _ _
  let I := Module.Free.ChooseBasisIndex (ResidueField R) ((ResidueField R) ⊗[R] M)
  let : Fintype I := Module.Free.ChooseBasisIndex.fintype (ResidueField R) ((ResidueField R) ⊗[R] M)
  let b := Module.Free.chooseBasis (ResidueField R) ((ResidueField R) ⊗[R] M)
  let g := TensorProduct.mk R (ResidueField R) M 1
  choose v hv using fun i : I => TensorProduct.mk_surjective R M (ResidueField R) Ideal.Quotient.mk_surjective (b i)
  refine ⟨I, inferInstance, Fintype.linearCombination R v, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis v b hv
  · intro c hc i
    have eq := congrArg g (LinearMap.mem_ker.mp hc)
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, map_zero] at eq
    apply (residue_eq_zero_iff _).mp
    apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => residue R (c j)) _ i
    simpa only [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul,
      ← hv] using eq

private abbrev DualObj (M : ModuleCat.{u} R) := ModuleCat.of R (Module.Dual R M)

private theorem dual_kernel_exact {P M : ModuleCat.{u} R} (f : P →ₗ[R] M)
    (hf : Function.Surjective f) (h : Subsingleton (Ext M (ModuleCat.of R R) 1)) :
    Function.Surjective (LinearMap.ker f).subtype.dualMap := by
  intro a
  obtain ⟨b, hb⟩ := extends_of_ext_one f.shortComplexKer (LinearMap.shortExact_shortComplexKer hf)
    (ModuleCat.of R R) h (ModuleCat.ofHom a)
  exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩

private theorem eval_kernel_injective {P M : ModuleCat.{u} R} [Module.IsReflexive R P]
    (f : P →ₗ[R] M) : Function.Injective (Module.Dual.eval R (LinearMap.ker f)) := by
  intro a b eq
  apply Subtype.ext
  apply (Module.bijective_dual_eval R P).1
  ext l
  exact LinearMap.congr_fun eq ((LinearMap.ker f).subtype.dualMap l)

private theorem reflexive_kernel {P M : ModuleCat.{u} R} [Module.IsReflexive R P]
    (f : P →ₗ[R] M) (hf : Function.Surjective f) (h : Subsingleton (Ext M (ModuleCat.of R R) 1))
    (hin : Function.Injective (Module.Dual.eval R M)) : Module.IsReflexive R (LinearMap.ker f) := by
  refine ⟨eval_kernel_injective f, ?_⟩
  intro k
  let i := (LinearMap.ker f).subtype
  obtain ⟨p, eq⟩ := (Module.bijective_dual_eval R P).2 (i.dualMap.dualMap k)
  have fp : f p = 0 := by
    apply hin
    ext l
    have e := LinearMap.congr_fun eq (f.dualMap l)
    have zero : i.dualMap (f.dualMap l) = 0 := by
      ext x
      change l (f x.val) = 0
      rw [x.property, map_zero]
    change l (f p) = k (i.dualMap (f.dualMap l)) at e
    change l (f p) = l 0
    rw [map_zero]
    simpa only [zero, map_zero] using e
  refine ⟨⟨p, fp⟩, ?_⟩
  ext l
  obtain ⟨b, rfl⟩ := dual_kernel_exact f hf h l
  exact LinearMap.congr_fun eq b

private theorem dual_ext_kernel {P M : ModuleCat.{u} R} [Module.Free R P] [Module.Finite R P]
    [Module.IsReflexive R M] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (h : Subsingleton (Ext M (ModuleCat.of R R) 1)) (t : ℕ)
    (hd : ∀ j < t, Subsingleton (Ext (DualObj M) (ModuleCat.of R R) (j+1))) :
    ∀ j < t+1, Subsingleton (Ext (ModuleCat.of R (Module.Dual R (LinearMap.ker f)))
      (ModuleCat.of R R) (j+1)) := by
  let i := (LinearMap.ker f).subtype
  have ex : Function.Exact f.dualMap i.dualMap :=
    LinearMap.exact_lcomp_of_exact_of_surjective R f.exact_subtype_ker_map hf
  let S := ModuleCat.shortComplexOfCompEqZero f.dualMap i.dualMap ex.linearMap_comp_eq_zero
  have hs := ModuleCat.shortComplex_shortExact S ex (LinearMap.dualMap_injective_of_surjective hf)
    (dual_kernel_exact f hf h)
  intro j hj
  cases j with
  | zero =>
    apply ext_one_of_extends S hs
    intro a
    obtain ⟨m, em⟩ := (Module.bijective_dual_eval R M).2 a.hom
    obtain ⟨p, hp⟩ := hf m
    refine ⟨ModuleCat.ofHom (Module.Dual.eval R P p), ?_⟩
    apply ModuleCat.hom_ext
    ext y
    exact (congrArg y hp).trans (LinearMap.congr_fun em y)
  | succ j => exact shift_up S hs _ j (hd j (by omega))

private structure Vanishing [IsLocalRing R] (M : ModuleCat.{u} R) : Prop where
  ring_ext : ∀ n, Subsingleton (Ext M (ModuleCat.of R R) (n+1))
  self_ext : ∀ n, Subsingleton (Ext M M (n+1))
  puncture : OnPuncture M

private theorem kernel_vanishing [IsLocalRing R] [IsNoetherianRing R] {P M : ModuleCat.{u} R}
    [Module.Free R P] [Module.Finite R P] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (v : Vanishing M) : Vanishing (ModuleCat.of R (LinearMap.ker f)) := by
  let S := f.shortComplexKer
  have hs := LinearMap.shortExact_shortComplexKer hf
  exact ⟨fun n => shift_down S hs _ n (v.ring_ext (n+1)),
    fun n => syzygy_self_ext S hs n (v.ring_ext (n+1)) (v.self_ext n),
    fun p => (localized_kernel_retract (P := P) (M := M) p.1.asIdeal.primeCompl f hf
      (v.puncture p)).1⟩

private theorem free_from_kernel [IsLocalRing R] [IsNoetherianRing R] {P M : ModuleCat.{u} R}
    [Module.Free R P] [Module.Finite R P] [Module.Finite R M] (f : P →ₗ[R] M)
    (hf : Function.Surjective f) (v : Vanishing M) (hk : Module.Free R (LinearMap.ker f)) :
    Module.Free R M := by
  let S := f.shortComplexKer
  have hs := LinearMap.shortExact_shortComplexKer hf
  obtain ⟨r, hr⟩ := extends_of_ext_one S hs S.X₁
    (ext_finite_free M S.X₁ 1 (v.ring_ext 0)) (𝟙 S.X₁)
  let split := ShortComplex.Splitting.ofExactOfRetraction S hs.exact r hr hs.epi_g
  have : Projective M := (Retract.mk split.s S.g split.s_g).projective
  have : Module.Projective R M := ModuleCat.projective_of_module_projective M
  exact Module.free_of_flat_of_isLocalRing

private theorem high_syzygy [IsLocalRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] (v : Vanishing M) (n : ℕ) :
    ∃ W : ModuleCat.{u} R, Module.Finite R W ∧ Vanishing W ∧ Module.IsReflexive R W ∧
      (∀ j < n, Subsingleton (Ext (DualObj W) (ModuleCat.of R R) (j+1))) ∧
      (Module.Free R W → Module.Free R M) := by
  induction n with
  | zero =>
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    let K := ModuleCat.of R (LinearMap.ker f)
    have vk := kernel_vanishing (P := ModuleCat.of R P) (M := M) f hf v
    obtain ⟨Q, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R K
    exact ⟨ModuleCat.of R (LinearMap.ker g), inferInstance,
      kernel_vanishing (P := ModuleCat.of R Q) (M := K) g hg vk,
      reflexive_kernel (P := ModuleCat.of R Q) (M := K) g hg (vk.ring_ext 0)
        (eval_kernel_injective (P := ModuleCat.of R P) (M := M) f),
      fun _ h => (Nat.not_lt_zero _ h).elim,
      fun h => free_from_kernel (P := ModuleCat.of R P) (M := M) f hf v
        (free_from_kernel (P := ModuleCat.of R Q) (M := K) g hg vk h)⟩
  | succ n ih =>
    obtain ⟨W, hfin, vw, href, hdual, descend⟩ := ih
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R W
    let F := ModuleCat.of R P
    exact ⟨ModuleCat.of R (LinearMap.ker f), inferInstance, kernel_vanishing (P := F) f hf vw,
      reflexive_kernel (P := F) f hf (vw.ring_ext 0) (Module.bijective_dual_eval R W).1,
      dual_ext_kernel (P := F) f hf (vw.ring_ext 0) n hdual,
      fun h => descend (free_from_kernel (P := F) f hf vw h)⟩

private theorem dual_on_puncture [IsLocalRing R] [IsNoetherianRing R] (X : ModuleCat.{u} R)
    [Module.Finite R X] (hx : OnPuncture X) : OnPuncture (DualObj X) := by
  intro p
  have : Module.Projective (Localization.AtPrime p.1.asIdeal)
      (LocalizedModule p.1.asIdeal.primeCompl X) := hx p
  have : Module.Flat (Localization.AtPrime p.1.asIdeal) (LocalizedModule p.1.asIdeal.primeCompl X) :=
    Module.Flat.of_projective
  have : Module.Free (Localization.AtPrime p.1.asIdeal) (LocalizedModule p.1.asIdeal.primeCompl X) :=
    Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R X := Module.finitePresentation_of_finite R X
  let A := Localization.AtPrime p.1.asIdeal
  let j := IsLocalizedModule.mapExtendScalars p.1.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl X) (Algebra.linearMap R A) A
  have mem : p.1 ∈ Module.freeLocus R (Module.Dual R X) :=
    (Module.mem_freeLocus_of_isLocalization p.1 A _ j).mpr inferInstance
  exact @Module.Projective.of_free (Localization.AtPrime p.1.asIdeal) _
    (LocalizedModule p.1.asIdeal.primeCompl (DualObj X)) _ _ mem

/-- A coordinate times a socle element descends if all relations have that
coordinate in the maximal ideal. We use this for a cover and a dual cover. -/
private theorem descend_coordinate [IsLocalRing R] {P M Z : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [AddCommGroup Z] [Module R Z] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (c : P →ₗ[R] R) (hc : ∀ x ∈ f.ker, c x ∈ maximalIdeal R)
    (z : Z) (hz : ∀ r ∈ maximalIdeal R, r • z = 0) :
    ∃ b : M →ₗ[R] Z, ∀ x, b (f x) = c x • z := by
  let a := (LinearMap.toSpanSingleton R Z z).comp c
  have h : f.ker ≤ a.ker := fun x hx => hz _ (hc x hx)
  refine ⟨(f.ker.liftQ a h).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap, fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- A minimal relation and its dual coordinate give a rank-one pairing.
An extension of this pairing would have trace both z and zero. -/
private theorem trace_obstruction [IsLocalRing R] {I J : Type u} [Fintype I] [Fintype J]
    (i₀ : I) (W Z : ModuleCat.{u} R)
    (f : (J → R) →ₗ[R] W) (hf : Function.Surjective f)
    (fm : ∀ v ∈ f.ker, ∀ j, v j ∈ maximalIdeal R)
    (g : (I → R) →ₗ[R] f.ker) (hg : Function.Surjective g)
    (gm : ∀ v ∈ g.ker, ∀ i, v i ∈ maximalIdeal R)
    (hw : Subsingleton (Ext W (ModuleCat.of R R) 1))
    (hq : Function.Surjective g.ker.subtype.dualMap)
    (z : Z) (hn : z ≠ 0) (hz : ∀ r ∈ maximalIdeal R, r • z = 0)
    (he : Subsingleton (Ext W (ModuleCat.of R (Module.Dual R g.ker →ₗ[R] Z)) 1)) : False := by
  classical
  let e (i : I) : I → R := fun k => if i = k then 1 else 0
  let u (j : J) : J → R := fun k => if j = k then 1 else 0
  let q := g.ker.subtype.dualMap
  let X := Module.Dual R g.ker
  let p (i : I) : X := q (LinearMap.proj i)
  let D (i : I) (j : J) := (g (e i)).val j
  -- Each relation among the restricted coordinates factors through g.
  -- The resulting functional on ker f extends to the free module by Ext¹(W,R) = 0.
  have qm (a : Module.Dual R (I → R)) (ha : a ∈ q.ker) : a (e i₀) ∈ maximalIdeal R := by
    obtain ⟨l, rfl⟩ := (LinearMap.exact_lcomp_of_exact_of_surjective R
      g.exact_subtype_ker_map hg a).mp ha
    obtain ⟨b, rfl⟩ := dual_kernel_exact (P := ModuleCat.of R (J → R)) (M := W) f hf hw l
    change b (g (e i₀)).val ∈ maximalIdeal R
    rw [LinearMap.pi_apply_eq_sum_univ b]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (fm _ (g (e i₀)).property j)
  obtain ⟨a, ha⟩ := descend_coordinate q hq (Module.Dual.eval R (I → R) (e i₀)) qm z hz
  have kill (r : R) (hr : r ∈ maximalIdeal R) : r • a = 0 := by
    ext x
    obtain ⟨l, rfl⟩ := hq x
    change r • a (q l) = 0
    rw [ha, smul_comm, hz _ hr, smul_zero]
  obtain ⟨c, hc⟩ := descend_coordinate g hg (LinearMap.proj i₀) (fun x hx => gm x hx i₀) a kill
  obtain ⟨b, hb⟩ := extends_of_ext_one f.shortComplexKer (LinearMap.shortExact_shortComplexKer hf)
    (ModuleCat.of R (X →ₗ[R] Z)) he (ModuleCat.ofHom c)
  -- Restricting b along g recovers the pairing, supported at (i₀,i₀).
  have row (i : I) : ∑ j, D i j • b (u j) (p i) = if i = i₀ then z else 0 := by
    have eq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hb) (g (e i))
    change b.hom (g (e i)).val = c (g (e i)) at eq
    rw [hc, LinearMap.pi_apply_eq_sum_univ b.hom] at eq
    have h := LinearMap.congr_fun eq (p i)
    rw [LinearMap.sum_apply, LinearMap.smul_apply] at h
    change _ = e i i₀ • a (q (LinearMap.proj i)) at h
    rw [ha] at h
    refine h.trans ?_
    change e i i₀ • e i₀ i • z = _
    by_cases hi : i = i₀ <;> simp [e, hi]
  -- Each column is a relation among the p i since g vanishes on its kernel.
  have col (j : J) : ∑ i, D i j • b (u j) (p i) = 0 := by
    have zero : ∑ i, D i j • p i = 0 := by
      ext y
      rw [LinearMap.sum_apply]
      have h := congrArg (fun w : f.ker => w.val j)
        ((LinearMap.pi_apply_eq_sum_univ g y.val).symm.trans y.property)
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply] at h
      change ∑ i, D i j * y.val i = 0
      simpa only [smul_eq_mul, mul_comm, D, e, Submodule.coe_zero, Pi.zero_apply] using h
    simpa only [map_sum, map_smul, map_zero] using congrArg (b (u j)) zero
  apply hn
  calc
    z = ∑ i, (if i = i₀ then z else 0) := by simp
    _ = ∑ i, ∑ j, D i j • b (u j) (p i) := Finset.sum_congr rfl fun i _ => (row i).symm
    _ = ∑ j, ∑ i, D i j • b (u j) (p i) := Finset.sum_comm
    _ = 0 := by simp [col]

open scoped Pointwise

open RingTheory.Sequence in
theorem exists_first_residue_ext [IsNoetherianRing R] [IsLocalRing R]
    (h₀ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1)) :
    ∃ t : ℕ, 2 ≤ t ∧ ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) t) ∧
      ∀ i < t, Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) i) := by
  classical
  let k := ModuleCat.of R (ResidueField R)
  let A := ModuleCat.of R R
  let m := maximalIdeal R
  have sm : m • (⊤ : Submodule R R) < ⊤ := by simpa [m] using (maximalIdeal.isMaximal R).lt_top
  have supp : Module.support R k = PrimeSpectrum.zeroLocus m := by
    change Module.support R (R ⧸ m) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have ex : ∃ i, ¬ Subsingleton (Ext k A i) := by
    by_contra! hz
    let d := m.spanFinrank
    obtain ⟨rs, len, _, reg⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext m (d+1)
      A sm k supp (fun i _ => hz i)
    have proper : Ideal.ofList rs ≠ ⊤ := by
      have h := reg.2
      simpa [A] using Ne.symm h
    have : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr proper
    have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs reg
    have lo : (d+1 : ℕ) ≤ ringKrullDim R := by
      rw [← hdim, len]
      simpa only [zero_add] using add_le_add_left
        (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ Ideal.ofList rs)) (↑(d + 1 : ℕ))
    have e : ((d+1 : ℕ) : WithBot ℕ∞) ≤ d := lo.trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
    exact (Nat.not_succ_le_self d) (by exact_mod_cast e)
  change ∃ t, 2 ≤ t ∧ ¬ Subsingleton (Ext k A t) ∧ ∀ i < t, Subsingleton (Ext k A i)
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, fun i hi => not_not.mp (Nat.find_min ex hi)⟩
  apply Nat.le_of_not_lt
  intro small
  change Nat.find ex < 2 at small
  rcases (show Nat.find ex = 0 ∨ Nat.find ex = 1 by omega) with e | e
  · exact Nat.find_spec ex (e ▸ h₀)
  · exact Nat.find_spec ex (e ▸ h₁)

private theorem transport_ext {X X' Y Y' : ModuleCat.{u} R} (e : X ≅ X') (f : Y ≅ Y') (n : ℕ)
    (h : Subsingleton (Ext X Y n)) : Subsingleton (Ext X' Y' n) := by
  let a := ((Abelian.extFunctor n).mapIso e.symm.op).app Y
  let b := (Abelian.extFunctorObj X' n).mapIso f
  exact (a.trans b).addCommGroupIsoToAddEquiv.subsingleton_congr.mp h

private theorem socle_element [IsLocalRing R] (Z : ModuleCat.{u} R)
    (hn : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) Z 0)) :
    ∃ z : Z, z ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • z = 0 := by
  let k := ModuleCat.of R (ResidueField R)
  have nh : ¬ Subsingleton (k →ₗ[R] Z) := fun h =>
    hn ((Ext.addEquiv₀.trans (ModuleCat.homAddEquiv (M := k) (N := Z))).subsingleton_congr.mpr h)
  obtain ⟨a, ha⟩ : ∃ a : k →ₗ[R] Z, a ≠ 0 := by
    by_contra! h
    exact nh ⟨fun x y => (h x).trans (h y).symm⟩
  obtain ⟨x, hx⟩ : ∃ x : k, a x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  refine ⟨a x, hx, fun r hr => ?_⟩
  rw [← a.map_smul]
  change a (residue R r * x) = 0
  rw [(residue_eq_zero_iff _).mpr hr, zero_mul, map_zero]

private theorem punctured_free [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (h₀ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1))
    (v : Vanishing M) : Module.Free R M := by
  classical
  obtain ⟨t, ht, nonzero, low⟩ := exists_first_residue_ext h₀ h₁
  obtain ⟨n, rfl⟩ : ∃ n, t = n+2 := ⟨t-2, by omega⟩
  obtain ⟨W, wfin, vw, wref, wd, descend⟩ := high_syzygy M v (n+2)
  apply descend
  obtain ⟨J, fj, f, hf, fmin⟩ := minimal_cover W
  let P := ModuleCat.of R (J → R)
  let K := ModuleCat.of R (LinearMap.ker f)
  have vk := kernel_vanishing (P := P) (M := W) f hf vw
  obtain ⟨I, fi, g, hg, gmin⟩ := minimal_cover K
  let Q := ModuleCat.of R (I → R)
  let Y := ModuleCat.of R (LinearMap.ker g)
  by_cases empty : IsEmpty I
  · have : Subsingleton K := hg.subsingleton
    exact free_from_kernel (P := P) (M := W) f hf vw (inferInstanceAs (Module.Free R K))
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  have kr : Module.IsReflexive R K :=
    reflexive_kernel (P := P) (M := W) f hf (vw.ring_ext 0) (Module.bijective_dual_eval R W).1
  have yr : Module.IsReflexive R Y :=
    reflexive_kernel (P := Q) (M := K) g hg (vk.ring_ext 0) (Module.bijective_dual_eval R K).1
  have kd := dual_ext_kernel (P := P) (M := W) f hf (vw.ring_ext 0) _ wd
  have yd := dual_ext_kernel (P := Q) (M := K) g hg (vk.ring_ext 0) _ kd
  let X := DualObj Y
  have hq := dual_kernel_exact (P := Q) (M := K) g hg (vk.ring_ext 0)
  have : Module.Finite R X := Module.Finite.of_surjective g.ker.subtype.dualMap hq
  have vy := kernel_vanishing (P := Q) (M := K) g hg vk
  have xf := dual_on_puncture Y vy.puncture
  have fr (j : ℕ) := ext_finite_free W P (j+1) (vw.ring_ext j)
  have gr (j : ℕ) := ext_finite_free W Q (j+1) (vw.ring_ext j)
  have sk := (shift_coeff W f.shortComplexKer (LinearMap.shortExact_shortComplexKer hf)
    (n+1) (fr n) (fr (n+1))).mp (vw.self_ext n)
  have sy := (shift_coeff W g.shortComplexKer (LinearMap.shortExact_shortComplexKer hg)
    (n+2) (gr (n+1)) (gr (n+2))).mp sk
  let ev : Y ≅ HomObj X (ModuleCat.of R R) := (Module.evalEquiv R Y).toModuleIso
  obtain ⟨Z, hz, he⟩ := test_module X W xf vw.puncture (n+2) (ModuleCat.of R R) nonzero low
    (fun j hj => yd j (by omega)) (transport_ext (Iso.refl W) ev _ sy)
  obtain ⟨z, hn, hkill⟩ := socle_element Z hz
  exact (trace_obstruction i₀ W Z f hf fmin g hg gmin (vw.ring_ext 0)
    hq z hn hkill he).elim

/-- The depth-at-least-two branch of the commutative Auslander–Reiten reduction. -/
theorem free_of_residue_ext_vanishing [IsNoetherianRing R] [IsLocalRing R]
    (h₀ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1))
    (N : ModuleCat.{u} R) [Module.Finite R N]
    (puncture : ∀ q : PrimeSpectrum R, q.asIdeal ≠ maximalIdeal R → q ∈ Module.freeLocus R N)
    (er : ∀ n : ℕ, Subsingleton (Ext N (ModuleCat.of R R) (n+1)))
    (em : ∀ n : ℕ, Subsingleton (Ext N N (n+1))) : Module.Free R N := by
  apply punctured_free N h₀ h₁
  refine ⟨er, em, fun q => ?_⟩
  exact @Module.Projective.of_free (Localization.AtPrime q.1.asIdeal) _
    (LocalizedModule q.1.asIdeal.primeCompl N) _ _ (puncture q.1 q.2)

end CommutativeARC

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1.H3 := by
  intro A _ _ _ _ hz ho N _ puncture er em
  exact CommutativeARC.free_of_residue_ext_vanishing hz ho N puncture er em
