import OMAStatements.S_mo_491233
import Mathlib

open OMA.S_mo_491233
open Representation
open scoped Polynomial

noncomputable section

namespace OMA

private abbrev Realified (W : Type) := RestrictScalars ℝ ℂ W

private def equivOfBijective {k G E F : Type} [Field k] [Monoid G]
    [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F]
    {ρ : Representation k G E} {σ : Representation k G F}
    (f : IntertwiningMap ρ σ) (hf : Function.Bijective f) : ρ.Equiv σ :=
  Representation.Equiv.mk (LinearEquiv.ofBijective f.toLinearMap hf) f.isIntertwining'

private theorem existsRetraction {G E F : Type} [Group G] [Finite G]
    [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    {ρ : Representation ℝ G E} {σ : Representation ℝ G F}
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ p : IntertwiningMap σ ρ, ∀ x, p (f x) = x := by
  let : NeZero (Nat.card G : ℝ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  let f' : ρ.asModule →ₗ[MonoidAlgebra ℝ G] σ.asModule :=
    MonoidAlgebra.equivariantOfLinearOfComm
      (σ.asModuleEquiv.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ ρ.asModuleEquiv.toLinearMap)
      (fun g v => by
        change σ.asModuleEquiv.symm (f (ρ.asModuleEquiv (MonoidAlgebra.single g 1 • v))) =
          MonoidAlgebra.single g 1 • σ.asModuleEquiv.symm (f (ρ.asModuleEquiv v))
        rw [ρ.asModuleEquiv_map_smul, ρ.asAlgebraHom_single_one, f.isIntertwining]
        exact σ.asModuleEquiv_symm_map_rho g _)
  obtain ⟨p, hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective f'
    (LinearMap.ker_eq_bot.mpr (σ.asModuleEquiv.symm.injective.comp
      (hf.comp ρ.asModuleEquiv.injective)))
  let p' : F →ₗ[ℝ] E :=
    ρ.asModuleEquiv.toLinearMap ∘ₗ p.restrictScalars ℝ ∘ₗ σ.asModuleEquiv.symm.toLinearMap
  refine ⟨p'.intertwiningMap_of_isIntertwiningMap σ ρ ?_, ?_⟩
  · intro g x
    have h := p.map_smul (MonoidAlgebra.of ℝ G g) (σ.asModuleEquiv.symm x)
    rw [← σ.asModuleEquiv_symm_map_rho] at h
    change ρ.asModuleEquiv (p (σ.asModuleEquiv.symm (σ g x))) =
      ρ g (ρ.asModuleEquiv (p (σ.asModuleEquiv.symm x)))
    rw [h, ρ.asModuleEquiv_map_smul, ρ.asAlgebraHom_of]
  · intro x
    exact congrArg ρ.asModuleEquiv (LinearMap.congr_fun hp (ρ.asModuleEquiv.symm x))

/-- Each affine family is injective away from the finite root set of its determinant. -/
private theorem simultaneouslyInjective {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (a b c d : Module.End ℝ E)
    (ha : Function.Injective a) (hc : Function.Injective (c + d)) :
    ∃ t : ℝ, Function.Injective (a + t • b) ∧ Function.Injective (c + t • d) := by
  classical
  let basis := Module.finBasis ℝ E
  let M := LinearMap.toMatrix basis basis
  let P (u v : Module.End ℝ E) : ℝ[X] :=
    ((M u).map (fun x => Polynomial.C x) +
      (Polynomial.X : ℝ[X]) • (M v).map (fun x => Polynomial.C x)).det
  have evalP (u v : Module.End ℝ E) (t : ℝ) :
      (P u v).eval t = LinearMap.det (u + t • v) := by
    change (Polynomial.evalRingHom t) _ = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix basis (u + t • v)]
    change _ = (M (u + t • v)).det
    rw [map_add M u (t • v), map_smul M t v]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact mul_comm _ _
  have det_iff (u : Module.End ℝ E) : LinearMap.det u ≠ 0 ↔ Function.Injective u := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]
  have hP : P a b ≠ 0 := by
    intro h
    have h' := evalP a b 0
    rw [h] at h'
    exact (det_iff a).2 ha (by simpa using h'.symm)
  have hQ : P c d ≠ 0 := by
    intro h
    have h' := evalP c d 1
    rw [h] at h'
    exact (det_iff (c + d)).2 hc (by simpa using h'.symm)
  obtain ⟨t, ht⟩ := ((Polynomial.finite_setOfPred_isRoot hP).union
    (Polynomial.finite_setOfPred_isRoot hQ)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, Polynomial.IsRoot, evalP, not_or] at ht
  exact ⟨t, (det_iff _).1 ht.1, (det_iff _).1 ht.2⟩

/-- An equivariant automorphism of the codomain carries one equivariant embedding
to the other. -/
private theorem moveEmbedding {G E F : Type} [Group G] [Finite G]
    [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {ρ : Representation ℝ G E} {σ : Representation ℝ G F}
    (f g : IntertwiningMap ρ σ) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ T : σ.Equiv σ, ∀ x, T (f x) = g x := by
  obtain ⟨p, hp⟩ := existsRetraction f hf
  obtain ⟨q, hq⟩ := existsRetraction g hg
  have hp' : Function.Injective (p.comp f).toLinearMap := by
    intro x y h
    simpa [hp] using h
  have hq' : Function.Injective ((p.comp g).toLinearMap +
      ((q - p).comp g).toLinearMap) := by
    intro x y h
    change p (g x) + (q (g x) - p (g x)) =
      p (g y) + (q (g y) - p (g y)) at h
    simpa [hq] using h
  obtain ⟨t, htf, htg⟩ := simultaneouslyInjective
    (p.comp f).toLinearMap ((q - p).comp f).toLinearMap
    (p.comp g).toLinearMap ((q - p).comp g).toLinearMap hp' hq'
  let r := p + t • (q - p)
  have hr₁ : Function.Injective (r.comp f) := by
    change Function.Injective (((p + t • (q - p)).toLinearMap).comp f.toLinearMap)
    rw [IntertwiningMap.add_toLinearMap, IntertwiningMap.toLinearMap_smul,
      LinearMap.add_comp, LinearMap.smul_comp]
    exact htf
  have hr₂ : Function.Injective (r.comp g) := by
    change Function.Injective (((p + t • (q - p)).toLinearMap).comp g.toLinearMap)
    rw [IntertwiningMap.add_toLinearMap, IntertwiningMap.toLinearMap_smul,
      LinearMap.add_comp, LinearMap.smul_comp]
    exact htg
  let e := equivOfBijective (r.comp f)
    ⟨hr₁, LinearMap.surjective_of_injective (f := (r.comp f).toLinearMap) hr₁⟩
  let s := e.symm.toIntertwiningMap.comp r
  have hs (x : E) : s (f x) = x := e.symm_apply_apply x
  let A := IntertwiningMap.id σ - f.comp s + g.comp s
  have hA (y : F) : A y = y - f (s y) + g (s y) := rfl
  have hinj : Function.Injective A := by
    change Function.Injective A.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    change A y = 0 at hy
    have hrs (y : F) : r (f (s y)) = r y := e.apply_symm_apply (r y)
    have h := congrArg (fun z => r z) hy
    rw [hA, map_add, map_sub, hrs, sub_self, zero_add, map_zero] at h
    have hz : s y = 0 := hr₂ (by simpa only [IntertwiningMap.comp_apply, map_zero] using h)
    simpa [hA, hz] using hy
  exact ⟨equivOfBijective A ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩,
    fun x => by change A (f x) = g x; rw [hA, hs, sub_self, zero_add]⟩

/-- Surjective intertwining maps with the same kernel have equivalent targets. -/
private def equivOfSameKernel {G M E F : Type} [Monoid G]
    [AddCommGroup M] [AddCommGroup E] [AddCommGroup F] [Module ℝ M] [Module ℝ E] [Module ℝ F]
    {ρ : Representation ℝ G M} {σ : Representation ℝ G E} {τ : Representation ℝ G F}
    (a : IntertwiningMap ρ σ) (b : IntertwiningMap ρ τ)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ x, a x = 0 ↔ b x = 0) : σ.Equiv τ := by
  have hk : LinearMap.ker a.toLinearMap = LinearMap.ker b.toLinearMap :=
    Submodule.ext h
  let e := (a.toLinearMap.quotKerEquivOfSurjective ha).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (b.toLinearMap.quotKerEquivOfSurjective hb))
  have he (x : M) : e (a x) = b x := by
    change e (a.toLinearMap x) = b.toLinearMap x
    simp only [e, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine Representation.Equiv.mk e (fun g => LinearMap.ext ?_)
  intro y
  obtain ⟨x, rfl⟩ := ha y
  change e (σ g (a x)) = τ g (e (a x))
  rw [← a.isIntertwining, he, he, b.isIntertwining]

section ComplexMaps

variable {G W U : Type} [Monoid G]
  [AddCommGroup W] [AddCommGroup U] [Module ℂ W] [Module ℂ U]

private def underlyingAddHom (f : (Realified W) →ₗ[ℝ] Realified U) : W →+ U :=
  (RestrictScalars.addEquiv ℝ ℂ U).toAddMonoidHom.comp
    (f.toAddMonoidHom.comp (RestrictScalars.addEquiv ℝ ℂ W).symm.toAddMonoidHom)

private theorem map_real (f : (Realified W) →ₗ[ℝ] Realified U) (r : ℝ) (w : W) :
    underlyingAddHom f ((r : ℂ) • w) = (r : ℂ) • underlyingAddHom f w := by
  change f (r • (RestrictScalars.addEquiv ℝ ℂ W).symm w) =
    r • f ((RestrictScalars.addEquiv ℝ ℂ W).symm w)
  exact f.map_smul r _

private def realifyMap {ρ : Representation ℂ G W} {σ : Representation ℂ G U}
    (f : IntertwiningMap ρ σ) : IntertwiningMap (realify ρ) (realify σ) where
  toLinearMap :=
    { toFun := fun w => f w
      map_add' := fun x y => f.map_add (x : W) (y : W)
      map_smul' := fun r x => f.map_smul (r : ℂ) (x : W) }
  isIntertwining' g := by
    ext x
    exact IntertwiningMap.isIntertwining ρ σ f g (RestrictScalars.addEquiv ℝ ℂ W x)

private theorem underlying_intertwines {ρ : Representation ℂ G W} {σ : Representation ℂ G U}
    (f : IntertwiningMap (realify ρ) (realify σ)) (g : G) (w : W) :
    underlyingAddHom f.toLinearMap (ρ g w) = σ g (underlyingAddHom f.toLinearMap w) := by
  exact IntertwiningMap.isIntertwining (realify ρ) (realify σ) f g
    ((RestrictScalars.addEquiv ℝ ℂ W).symm w)

/-- Twice the complex-linear part of a real intertwining map. -/
private def linearPart {ρ : Representation ℂ G W} {σ : Representation ℂ G U}
    (f : IntertwiningMap (realify ρ) (realify σ)) : IntertwiningMap ρ σ := by
  let F := underlyingAddHom f.toLinearMap
  let L : W → U := fun w => F w - Complex.I • F (Complex.I • w)
  have hI (x : W) : L (Complex.I • x) = Complex.I • L x := by
    simp only [L, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
      map_neg, smul_neg, sub_neg_eq_add, add_comm]
  have hR (r : ℝ) (x : W) : L ((r : ℂ) • x) = (r : ℂ) • L x := by
    have hc : Complex.I • ((r : ℂ) • x) = (r : ℂ) • (Complex.I • x) := smul_comm _ _ _
    have hc' : Complex.I • ((r : ℂ) • F (Complex.I • x)) =
        (r : ℂ) • (Complex.I • F (Complex.I • x)) := smul_comm _ _ _
    simp only [L, hc, F, map_real, hc', smul_sub]
  have hAdd (x y : W) : L (x + y) = L x + L y := by
    simp only [L, smul_add, map_add]
    abel
  let L' : W →ₗ[ℂ] U :=
    { toFun := L
      map_add' := hAdd
      map_smul' := fun z x => by
        change L (z • x) = z • L x
        calc
          _ = L ((z.re : ℂ) • x + (z.im : ℂ) • (Complex.I • x)) := by
            rw [smul_smul, ← add_smul, Complex.re_add_im]
          _ = _ := by
            rw [hAdd, hR, hR, hI, smul_smul, ← add_smul, Complex.re_add_im] }
  refine L'.intertwiningMap_of_isIntertwiningMap ρ σ (fun g x => ?_)
  change F (ρ g x) - Complex.I • F (Complex.I • ρ g x) =
    σ g (F x - Complex.I • F (Complex.I • x))
  rw [← map_smul (ρ g) Complex.I x, map_sub, map_smul (σ g) Complex.I (F (Complex.I • x)),
    underlying_intertwines f g x, underlying_intertwines f g (Complex.I • x)]

private theorem linearPart_apply {ρ : Representation ℂ G W} {σ : Representation ℂ G U}
    (f : IntertwiningMap (realify ρ) (realify σ)) (w : W) :
    linearPart f w = underlyingAddHom f.toLinearMap w -
      Complex.I • underlyingAddHom f.toLinearMap (Complex.I • w) := rfl

/-- The image of the kernel of the complex-linear part is a complex subrepresentation. -/
private def imageOfKernel {ρ : Representation ℂ G W} {σ : Representation ℂ G U}
    (f : IntertwiningMap (realify ρ) (realify σ)) : Subrepresentation σ where
  toSubmodule :=
    { carrier := {u | ∃ w, linearPart f w = 0 ∧ underlyingAddHom f.toLinearMap w = u}
      zero_mem' := ⟨0, map_zero _, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨w + v, by simp only [map_add, hw, hv, add_zero], map_add _ _ _⟩
      smul_mem' := by
        rintro z _ ⟨w, hw, rfl⟩
        let F := underlyingAddHom f.toLinearMap
        have hI : F (Complex.I • w) = -(Complex.I • F w) := by
          have hw' : F w = Complex.I • F (Complex.I • w) :=
            sub_eq_zero.mp ((linearPart_apply f w).symm.trans hw)
          rw [hw', smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
        refine ⟨(z.re : ℂ) • w - (z.im : ℂ) • (Complex.I • w), ?_, ?_⟩
        · simp only [map_sub, map_smul, hw, smul_zero, sub_zero]
        · change F ((z.re : ℂ) • w - (z.im : ℂ) • (Complex.I • w)) = z • F w
          rw [map_sub, map_real f.toLinearMap, map_real f.toLinearMap, hI, smul_neg,
            sub_neg_eq_add, smul_smul, ← add_smul, Complex.re_add_im] }
  apply_mem_toSubmodule := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨ρ g w, by rw [(linearPart f).isIntertwining, hw, map_zero],
      underlying_intertwines f g w⟩

private def quotientRep {ρ : Representation ℂ G W} (S : Subrepresentation ρ) :
    Representation ℂ G (W ⧸ S.toSubmodule) :=
  ρ.quotient S.toSubmodule S.apply_mem_toSubmodule

private def quotientMap {ρ : Representation ℂ G W} (S : Subrepresentation ρ) :
    IntertwiningMap (realify ρ) (realify (quotientRep S)) :=
  realifyMap (S.toSubmodule.mkQ.intertwiningMap_of_isIntertwiningMap ρ (quotientRep S)
    (fun _ _ => rfl))

private theorem quotientMap_surjective {ρ : Representation ℂ G W} (S : Subrepresentation ρ) :
    Function.Surjective (quotientMap S) := by
  change Function.Surjective S.toSubmodule.mkQ
  exact S.toSubmodule.mkQ_surjective

private theorem quotientMap_eq_zero {ρ : Representation ℂ G W} (S : Subrepresentation ρ)
    (w : Realified W) : quotientMap S w = 0 ↔
      RestrictScalars.addEquiv ℝ ℂ W w ∈ S.toSubmodule := by
  let x := RestrictScalars.addEquiv ℝ ℂ W w
  change (Submodule.Quotient.mk x : W ⧸ S.toSubmodule) = 0 ↔ x ∈ S.toSubmodule
  exact Submodule.Quotient.mk_eq_zero S.toSubmodule

end ComplexMaps

section Cancellation

variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℝ V]

-- Use the restricted scalar action with the additive group underlying the real vector space.
local instance realifiedModule (W : Type) [AddCommGroup W] [Module ℂ W] :
    @Module ℝ (Realified W) _
      (@AddCommGroup.toAddCommMonoid _ (instAddCommGroupRestrictScalars ℝ ℂ W)) :=
  RestrictScalars.module ℝ ℂ W

private theorem finiteRealification (W : Type) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] : FiniteDimensional ℝ (Realified W) := by
  let : Module ℝ W := Module.restrictScalars ℝ ℂ W
  let : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W
  exact FiniteDimensional.trans ℝ ℂ W

private theorem cancelComplex (ρV : Representation ℝ G V) (n : ℕ) :
    ∀ {W U : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (ρW : Representation ℂ G W) (ρU : Representation ℂ G U),
      Module.finrank ℂ W = n →
      (ρV.prod (realify ρW)).Equiv (realify ρU) →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : FiniteDimensional ℂ X)
        (ρX : Representation ℂ G X), Nonempty (ρV.Equiv (realify ρX)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W U _ _ _ _ _ _ ρW ρU hn e
    let f := e.toIntertwiningMap.comp (IntertwiningMap.inr ℝ ρV (realify ρW))
    have he (w : Realified W) : f w = e (0, w) := rfl
    have e_inj : Function.Injective e := e.toLinearEquiv.injective
    have hf : Function.Injective f := by
      intro x y hxy
      rw [he, he] at hxy
      exact congrArg Prod.snd (e_inj hxy)
    by_cases h : Function.Injective (linearPart f)
    · -- Replace the real embedding by the complex-linear embedding.
      let : FiniteDimensional ℝ (Realified W) := finiteRealification W
      let : FiniteDimensional ℝ (Realified U) := finiteRealification U
      let g := realifyMap (linearPart f)
      have hg : Function.Injective g := by
        intro x y hxy
        have hxy' : linearPart f (RestrictScalars.addEquiv ℝ ℂ W x) =
            linearPart f (RestrictScalars.addEquiv ℝ ℂ W y) := hxy
        exact (RestrictScalars.addEquiv ℝ ℂ W).injective (h hxy')
      obtain ⟨T, hT⟩ := moveEmbedding f g hf hg
      let T' : Realified U ≃ₗ[ℝ] Realified U := T.toLinearEquiv
      let S := (linearPart f).range
      let a := IntertwiningMap.fst ℝ ρV (realify ρW)
      let b := (quotientMap S).comp (T.toIntertwiningMap.comp e.toIntertwiningMap)
      have hb : Function.Surjective b :=
        (quotientMap_surjective S).comp (T'.surjective.comp e.surjective)
      have hk (x : V × (Realified W)) : a x = 0 ↔ b x = 0 := by
        obtain ⟨v, w⟩ := x
        change v = 0 ↔ quotientMap S (T' (e (v, w))) = 0
        rw [quotientMap_eq_zero]
        change v = 0 ↔ ∃ z : W, linearPart f z = (T' (e (v, w)) : U)
        constructor
        · rintro rfl
          exact ⟨w, (hT w).symm⟩
        · rintro ⟨z, hz⟩
          have heq : T' (e (0, z)) = T' (e (v, w)) := (hT z).trans hz
          exact (congrArg Prod.fst (e_inj (T'.injective heq))).symm
      exact ⟨U ⧸ S.toSubmodule, inferInstance, inferInstance, inferInstance, quotientRep S,
        ⟨equivOfSameKernel a b (fun v => ⟨(v, 0), rfl⟩) hb hk⟩⟩
    · -- Quotient by the kernel and its image to reduce the stabilizing dimension.
      let A := (linearPart f).ker
      let S := imageOfKernel f
      have hA : A.toSubmodule ≠ ⊥ := fun heq =>
        h ((LinearMap.ker_eq_bot (f := (linearPart f).toLinearMap)).mp heq)
      have hlt : Module.finrank ℂ (W ⧸ A.toSubmodule) < n := by
        have hpos : 0 < Module.finrank ℂ A.toSubmodule :=
          Nat.pos_of_ne_zero (fun heq => hA (Submodule.finrank_eq_zero.mp heq))
        have hadd := A.toSubmodule.finrank_quotient_add_finrank
        omega
      let a := (IntertwiningMap.fst ℝ ρV (realify ρW)).prod
        ((quotientMap A).comp (IntertwiningMap.snd ℝ ρV (realify ρW)))
      let b := (quotientMap S).comp e.toIntertwiningMap
      have ha : Function.Surjective a := by
        rintro ⟨v, y⟩
        obtain ⟨w, rfl⟩ := quotientMap_surjective A y
        exact ⟨(v, w), rfl⟩
      have hb : Function.Surjective b := (quotientMap_surjective S).comp e.surjective
      have hk (x : V × (Realified W)) : a x = 0 ↔ b x = 0 := by
        obtain ⟨v, w⟩ := x
        change (v, quotientMap A w) = (0, 0) ↔ quotientMap S (e (v, w)) = 0
        rw [Prod.mk.injEq, quotientMap_eq_zero, quotientMap_eq_zero]
        change v = 0 ∧ linearPart f w = 0 ↔
          ∃ z : W, linearPart f z = 0 ∧ (f z : U) = (e (v, w) : U)
        constructor
        · rintro ⟨rfl, hw⟩
          exact ⟨w, hw, rfl⟩
        · rintro ⟨z, hz, heq⟩
          have heq' : e (0, z) = e (v, w) := heq
          have hp := e_inj heq'
          have hzw : z = (RestrictScalars.addEquiv ℝ ℂ W w) := congrArg Prod.snd hp
          refine ⟨(congrArg Prod.fst hp).symm, ?_⟩
          change linearPart f (RestrictScalars.addEquiv ℝ ℂ W w) = 0
          rwa [← hzw]
      exact ih _ hlt (quotientRep A) (quotientRep S) rfl (equivOfSameKernel a b ha hb hk)

end Cancellation

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_491233.main := by
  intro G V _ _ _ _ _ ρV h
  obtain ⟨W, U, _, _, _, _, _, _, ρW, ρU, ⟨e⟩⟩ := h
  exact OMA.cancelComplex ρV (Module.finrank ℂ W) ρW ρU rfl e
