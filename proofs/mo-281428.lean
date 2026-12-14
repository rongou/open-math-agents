import OMAStatements.S_mo_281428

namespace OMA.P_mo_281428

open MulOpposite OMA.S_mo_281428

/-! ### Section 1: Balanced Tensor Product API over Noncommutative Rings -/

section BalancedTensorAPI

variable {S : Type} [Ring S]
variable {N : Type} [AddCommGroup N] [Module Sᵐᵒᵖ N]
variable {M : Type} [AddCommGroup M] [Module S M]

private lemma tmul_add_left (n₁ n₂ : N) (m : M) :
    tmul S N M (n₁ + n₂) m = tmul S N M n₁ m + tmul S N M n₂ m := by
  dsimp only [tmul]
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (n₁ + n₂, m) - FreeAbelianGroup.of (n₁, m) -
      FreeAbelianGroup.of (n₂, m) ∈ BalancedTensorRel S N M :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨n₁, n₂, m, rfl⟩))
  have hneg := (BalancedTensorRel S N M).neg_mem hmem
  convert hneg using 1
  abel

private lemma tmul_add_right (n : N) (m₁ m₂ : M) :
    tmul S N M n (m₁ + m₂) = tmul S N M n m₁ + tmul S N M n m₂ := by
  dsimp only [tmul]
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (n, m₁ + m₂) - FreeAbelianGroup.of (n, m₁) -
      FreeAbelianGroup.of (n, m₂) ∈ BalancedTensorRel S N M :=
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨n, m₁, m₂, rfl⟩))
  have hneg := (BalancedTensorRel S N M).neg_mem hmem
  convert hneg using 1
  abel

private lemma tmul_smul (s : S) (n : N) (m : M) :
    tmul S N M (op s • n) m = tmul S N M n (s • m) := by
  dsimp only [tmul]
  rw [QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (op s • n, m) - FreeAbelianGroup.of (n, s • m) ∈
      BalancedTensorRel S N M :=
    AddSubgroup.subset_closure (Or.inr ⟨s, n, m, rfl⟩)
  have hneg := (BalancedTensorRel S N M).neg_mem hmem
  convert hneg using 1
  abel

private lemma tmul_zero_left (m : M) : tmul S N M 0 m = 0 := by
  have h := tmul_add_left (S := S) (0 : N) 0 m
  rw [zero_add] at h
  have h2 := congr_arg (fun z => z - tmul S N M 0 m) h
  simpa using h2.symm

private lemma tmul_zero_right (n : N) : tmul S N M n 0 = 0 := by
  have h := tmul_add_right (S := S) n (0 : M) 0
  rw [zero_add] at h
  have h2 := congr_arg (fun z => z - tmul S N M n 0) h
  simpa using h2.symm

private lemma tmul_neg_right (n : N) (m : M) : tmul S N M n (-m) = -tmul S N M n m := by
  apply eq_neg_of_add_eq_zero_left
  rw [← tmul_add_right, neg_add_cancel, tmul_zero_right]

private lemma tmul_sub_right (n : N) (m₁ m₂ : M) :
    tmul S N M n (m₁ - m₂) = tmul S N M n m₁ - tmul S N M n m₂ := by
  rw [sub_eq_add_neg, tmul_add_right, tmul_neg_right, ← sub_eq_add_neg]

private noncomputable def balancedLift {A : Type} [AddCommGroup A]
    (f : N → M → A)
    (haddL : ∀ n₁ n₂ m, f (n₁ + n₂) m = f n₁ m + f n₂ m)
    (haddR : ∀ n m₁ m₂, f n (m₁ + m₂) = f n m₁ + f n m₂)
    (hbal : ∀ (s : S) n m, f (op s • n) m = f n (s • m)) :
    BalancedTensor S N M →+ A :=
  QuotientAddGroup.lift (BalancedTensorRel S N M)
    (FreeAbelianGroup.lift (fun p : N × M => f p.1 p.2))
    (by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with (⟨n₁, n₂, m, rfl⟩ | ⟨n, m₁, m₂, rfl⟩) | ⟨s, n, m, rfl⟩
        · simp [haddL]
        · simp [haddR]
        · simp [hbal]
      | zero => exact AddSubgroup.zero_mem _
      | add x y _ _ hx hy => exact AddSubgroup.add_mem _ hx hy
      | neg x _ hx => exact AddSubgroup.neg_mem _ hx)

private lemma balancedLift_tmul {A : Type} [AddCommGroup A]
    (f : N → M → A) (haddL haddR hbal) (n : N) (m : M) :
    balancedLift (S := S) f haddL haddR hbal (tmul S N M n m) = f n m := by
  simp [balancedLift, tmul]

private lemma balanced_hom_ext {A : Type} [AddCommGroup A]
    {φ ψ : BalancedTensor S N M →+ A}
    (h : ∀ n m, φ (tmul S N M n m) = ψ (tmul S N M n m)) : φ = ψ := by
  apply AddMonoidHom.ext
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of p => exact h p.1 p.2
    | neg p hp => simp [hp]
    | add a b ha hb => simp [ha, hb]

private noncomputable def tensorMapRight {M₁ M₂ : Type} [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (f : M₁ →ₗ[S] M₂) :
    BalancedTensor S N M₁ →+ BalancedTensor S N M₂ :=
  balancedLift (fun n m => tmul S N M₂ n (f m))
    (fun n₁ n₂ m => tmul_add_left n₁ n₂ (f m))
    (fun n m₁ m₂ => by rw [map_add, tmul_add_right])
    (fun s n m => by rw [map_smul, tmul_smul])

private lemma tensorMapRight_tmul {M₁ M₂ : Type} [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (f : M₁ →ₗ[S] M₂) (n : N) (m : M₁) :
    tensorMapRight (S := S) (N := N) f (tmul S N M₁ n m) = tmul S N M₂ n (f m) :=
  balancedLift_tmul _ _ _ _ n m

private lemma tensorMapRight_id :
    tensorMapRight (S := S) (N := N) (LinearMap.id : M →ₗ[S] M) = AddMonoidHom.id _ := by
  apply balanced_hom_ext
  intro n m
  simp [tensorMapRight_tmul]

private lemma tensorMapRight_comp {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] [AddCommGroup M₃] [Module S M₃]
    (g : M₂ →ₗ[S] M₃) (f : M₁ →ₗ[S] M₂) :
    tensorMapRight (S := S) (N := N) (g.comp f) =
      (tensorMapRight (S := S) (N := N) g).comp (tensorMapRight (S := S) (N := N) f) := by
  apply balanced_hom_ext
  intro n m
  simp [tensorMapRight_tmul]

private lemma tensorMapRight_add {M₁ M₂ : Type} [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (f g : M₁ →ₗ[S] M₂) :
    tensorMapRight (S := S) (N := N) (f + g) =
      tensorMapRight (S := S) (N := N) f + tensorMapRight (S := S) (N := N) g := by
  apply balanced_hom_ext
  intro n m
  simp [tensorMapRight_tmul, tmul_add_right]

private lemma tensorMapRight_sub {M₁ M₂ : Type} [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] (f g : M₁ →ₗ[S] M₂) :
    tensorMapRight (S := S) (N := N) (f - g) =
      tensorMapRight (S := S) (N := N) f - tensorMapRight (S := S) (N := N) g := by
  apply balanced_hom_ext
  intro n m
  simp [tensorMapRight_tmul, tmul_sub_right]

private lemma tensorMapRight_zero {M₁ M₂ : Type} [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] :
    tensorMapRight (S := S) (N := N) (0 : M₁ →ₗ[S] M₂) = 0 := by
  apply balanced_hom_ext
  intro n m
  simp [tensorMapRight_tmul, tmul_zero_right]

end BalancedTensorAPI

/-! ### Section 2: Smash Product Action on `S / I` and `S`-Projectivity of `SΛ`-Projectives -/

section SmashModule

variable {S : Type} [Ring S] {Λ : Type} [Group Λ] [MulSemiringAction Λ S]

private lemma single_one_mul_single_inv (g : Λ) (s : S) :
    SkewMonoidAlgebra.single (1 : Λ) s * SkewMonoidAlgebra.single g⁻¹ (1 : S) =
      SkewMonoidAlgebra.single g⁻¹ (1 : S) * SkewMonoidAlgebra.single (1 : Λ) (g • s) := by
  rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single]
  simp

private lemma single_mul_single_one (g : Λ) (s : S) :
    SkewMonoidAlgebra.single g (1 : S) * SkewMonoidAlgebra.single (1 : Λ) s =
      SkewMonoidAlgebra.single (1 : Λ) (g • s) * SkewMonoidAlgebra.single g (1 : S) := by
  rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single]
  simp

private lemma single_inv_mul_single (g : Λ) :
    SkewMonoidAlgebra.single g⁻¹ (1 : S) * SkewMonoidAlgebra.single g (1 : S) = 1 := by
  rw [SkewMonoidAlgebra.single_mul_single, inv_mul_cancel, smul_one, mul_one]
  rfl

/-- Construct the canonical left `SΛ`-module structure on `I.ringCon.Quotient` when `Λ` preserves `I`. -/
private noncomputable def quotientSmashHom (I : TwoSidedIdeal S)
    (hI : ∀ (g : Λ) (x : S), x ∈ I → g • x ∈ I) :
    SkewMonoidAlgebra S Λ →+* Module.End ℤ I.ringCon.Quotient :=
  let leftMul : S →+* Module.End ℤ I.ringCon.Quotient :=
    { toFun := fun s =>
        { toFun := fun q => I.ringCon.mk' s * q
          map_add' := fun a b => mul_add _ a b
          map_smul' := fun n a => map_zsmul (AddMonoidHom.mulLeft (I.ringCon.mk' s)) n a }
      map_one' := by ext q; simp
      map_mul' := fun s₁ s₂ => by ext q; simp [mul_assoc]
      map_zero' := by ext q; simp
      map_add' := fun s₁ s₂ => by ext q; simp [add_mul] }
  let gActFun : Λ → I.ringCon.Quotient →+ I.ringCon.Quotient := fun g =>
    { toFun := fun q =>
        Quotient.liftOn' q (fun x => I.ringCon.mk' (g • x))
          (fun a b hab => by
            have hrel : I.ringCon a b := hab
            rw [I.rel_iff] at hrel
            have hmem : g • (a - b) ∈ I := hI g (a - b) hrel
            rw [smul_sub] at hmem
            exact Quotient.sound' ((I.rel_iff _ _).mpr hmem))
      map_zero' := by change I.ringCon.mk' (g • (0 : S)) = 0; simp
      map_add' := fun a b => by
        refine Quotient.inductionOn₂' a b fun x y => ?_
        change I.ringCon.mk' (g • (x + y)) = I.ringCon.mk' (g • x) + I.ringCon.mk' (g • y)
        rw [smul_add, map_add] }
  let gAct : Λ →* Module.End ℤ I.ringCon.Quotient :=
    { toFun := fun g =>
        { toFun := gActFun g
          map_add' := (gActFun g).map_add'
          map_smul' := fun n a => (gActFun g).map_zsmul n a }
      map_one' := by
        ext q
        refine Quotient.inductionOn' q fun x => ?_
        change I.ringCon.mk' ((1 : Λ) • x) = I.ringCon.mk' x
        rw [one_smul]
      map_mul' := fun g₁ g₂ => by
        ext q
        refine Quotient.inductionOn' q fun x => ?_
        change I.ringCon.mk' ((g₁ * g₂) • x) = I.ringCon.mk' (g₁ • (g₂ • x))
        rw [mul_smul] }
  SkewMonoidAlgebra.liftNCRingHom leftMul gAct (fun {s g} => by
    ext q
    refine Quotient.inductionOn' q fun x => ?_
    change I.ringCon.mk' (g • s) * I.ringCon.mk' (g • x) = I.ringCon.mk' (g • (s * x))
    rw [← map_mul, smul_mul'])

private noncomputable abbrev quotientSmashModule (I : TwoSidedIdeal S)
    (hI : ∀ (g : Λ) (x : S), x ∈ I → g • x ∈ I) :
    Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient :=
  Module.compHom I.ringCon.Quotient (quotientSmashHom I hI)

private lemma quotientSmashModule_single (I : TwoSidedIdeal S)
    (hI : ∀ (g : Λ) (x : S), x ∈ I → g • x ∈ I) (g : Λ) (s x : S) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (quotientSmashModule I hI).toSMul)
      (SkewMonoidAlgebra.single g s) (I.ringCon.mk' x) = I.ringCon.mk' (s * g • x) := by
  change quotientSmashHom I hI (SkewMonoidAlgebra.single g s) (I.ringCon.mk' x) =
    I.ringCon.mk' (s * g • x)
  dsimp only [quotientSmashHom, SkewMonoidAlgebra.liftNCRingHom]
  change ((SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single g s) :
    Module.End ℤ I.ringCon.Quotient)) (I.ringCon.mk' x) = I.ringCon.mk' (s * g • x)
  rw [SkewMonoidAlgebra.liftNC_single]
  change I.ringCon.mk' s * I.ringCon.mk' (g • x) = I.ringCon.mk' (s * g • x)
  rw [← map_mul]

/-- Every projective left `SΛ`-module is projective as a left `S`-module via `singleOneRingHom`. -/
private lemma projective_restrict_S (P : Type) [AddCommGroup P] [Module (SkewMonoidAlgebra S Λ) P]
    [Module.Projective (SkewMonoidAlgebra S Λ) P] :
    @Module.Projective S _ P _
      (Module.compHom P (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))) := by
  let _ : Module S P := Module.compHom P (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  let _ : Module S (P →₀ SkewMonoidAlgebra S Λ) :=
    Module.compHom (P →₀ SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  have hcoeff_add : ∀ (a₁ a₂ : SkewMonoidAlgebra S Λ), (a₁ + a₂).coeff = a₁.coeff + a₂.coeff :=
    fun a₁ a₂ => map_add SkewMonoidAlgebra.coeffAddEquiv a₁ a₂
  have hsmul_coeff : ∀ (s : S) (a : SkewMonoidAlgebra S Λ),
      (SkewMonoidAlgebra.single (1 : Λ) s * a).coeff = s • a.coeff := by
    intro s a
    ext x
    exact SkewMonoidAlgebra.coeff_single_one_mul a s x
  let toFun : (P →₀ SkewMonoidAlgebra S Λ) →ₗ[S] ((P × Λ) →₀ S) :=
    { toFun := fun f =>
        f.sum fun p a => a.coeff.mapDomain (fun g => (p, g))
      map_add' := fun f₁ f₂ => by
        classical
        rw [Finsupp.sum_add_index']
        · intro p; simp
        · intro p a₁ a₂; rw [hcoeff_add, Finsupp.mapDomain_add]
      map_smul' := fun s f => by
        classical
        change (SkewMonoidAlgebra.single (1 : Λ) s • f).sum
            (fun p a => a.coeff.mapDomain (fun g => (p, g))) =
          s • f.sum (fun p a => a.coeff.mapDomain (fun g => (p, g)))
        rw [Finsupp.sum_smul_index' (fun p => by simp)]
        rw [Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only
        rw [smul_eq_mul, hsmul_coeff, Finsupp.mapDomain_smul] }
  let invFun : ((P × Λ) →₀ S) →ₗ[S] (P →₀ SkewMonoidAlgebra S Λ) :=
    { toFun := fun h =>
        h.sum fun pg s => Finsupp.single pg.1 (SkewMonoidAlgebra.single pg.2 s)
      map_add' := fun h₁ h₂ => by
        classical
        rw [Finsupp.sum_add_index']
        · intro pg; simp
        · intro pg s₁ s₂; rw [SkewMonoidAlgebra.single_add, Finsupp.single_add]
      map_smul' := fun s h => by
        classical
        change (s • h).sum (fun pg r => Finsupp.single pg.1 (SkewMonoidAlgebra.single pg.2 r)) =
          SkewMonoidAlgebra.single (1 : Λ) s •
            h.sum (fun pg r => Finsupp.single pg.1 (SkewMonoidAlgebra.single pg.2 r))
        rw [Finsupp.sum_smul_index' (fun pg => by simp)]
        rw [Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun pg _ => ?_
        dsimp only
        rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, SkewMonoidAlgebra.single_mul_single,
          one_mul, one_smul] }
  have hleft : ∀ f, invFun (toFun f) = f := by
    intro f
    classical
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single p a =>
      have h1 : toFun (Finsupp.single p a) = a.coeff.mapDomain (fun g => (p, g)) := by
        dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simp)]
      rw [h1]
      dsimp only [invFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_mapDomain_index (by simp) (fun g s₁ s₂ => by
        rw [SkewMonoidAlgebra.single_add, Finsupp.single_add])]
      have hsum : (∑ x ∈ a.coeff.support, Finsupp.single p (SkewMonoidAlgebra.single x (a.coeff x))) =
          Finsupp.single p (∑ x ∈ a.coeff.support, SkewMonoidAlgebra.single x (a.coeff x)) :=
        (map_sum (Finsupp.singleAddHom p)
          (fun g => SkewMonoidAlgebra.single g (a.coeff g)) a.coeff.support).symm
      change (∑ x ∈ a.coeff.support, Finsupp.single p (SkewMonoidAlgebra.single x (a.coeff x))) =
        Finsupp.single p a
      rw [hsum]
      congr 1
      exact SkewMonoidAlgebra.sum_single a
  have hright : ∀ h, toFun (invFun h) = h := by
    intro h
    classical
    induction h using Finsupp.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | single pg s =>
      dsimp only [invFun, toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum_single_index (by simp)]
      change (Finsupp.single pg.2 s).mapDomain (fun g => (pg.1, g)) = Finsupp.single pg s
      rw [Finsupp.mapDomain_single]
  let e : (P →₀ SkewMonoidAlgebra S Λ) ≃ₗ[S] ((P × Λ) →₀ S) :=
    LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
  have hprojF : Module.Projective S (P →₀ SkewMonoidAlgebra S Λ) :=
    Module.Projective.of_equiv' e.symm
  let linComb : (P →₀ SkewMonoidAlgebra S Λ) →ₗ[SkewMonoidAlgebra S Λ] P :=
    Finsupp.linearCombination (SkewMonoidAlgebra S Λ) (id : P → P)
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective linComb
    (LinearMap.range_eq_top.mpr (Finsupp.linearCombination_id_surjective (SkewMonoidAlgebra S Λ) P))
  let projS : (P →₀ SkewMonoidAlgebra S Λ) →ₗ[S] P :=
    { toFun := linComb
      map_add' := linComb.map_add'
      map_smul' := fun s x => linComb.map_smul' (SkewMonoidAlgebra.singleOneRingHom s) x }
  let secS : P →ₗ[S] (P →₀ SkewMonoidAlgebra S Λ) :=
    { toFun := sec
      map_add' := sec.map_add'
      map_smul' := fun s x => sec.map_smul' (SkewMonoidAlgebra.singleOneRingHom s) x }
  have hcomp : projS.comp secS = LinearMap.id := by
    ext x
    exact LinearMap.congr_fun hsec x
  exact Module.Projective.of_split secS projS hcomp

end SmashModule

/-! ### Section 3: Free/Projective Resolution Existence -/

section ResolutionExistence

private structure ResStep (R : Type) [Ring R] where
  carrier : Type
  acg : AddCommGroup carrier
  mod : Module R carrier
  proj : Module.Projective R carrier
  sub : Submodule R carrier

local instance {R : Type} [Ring R] (st : ResStep R) : AddCommGroup st.carrier := st.acg
local instance {R : Type} [Ring R] (st : ResStep R) : Module R st.carrier := st.mod
local instance {R : Type} [Ring R] (st : ResStep R) : Module.Projective R st.carrier := st.proj

private noncomputable def buildResSteps (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] :
    ℕ → ResStep R
  | 0 =>
    { carrier := M →₀ R
      acg := inferInstance
      mod := inferInstance
      proj := inferInstance
      sub := LinearMap.ker (Finsupp.linearCombination R (id : M → M)) }
  | n + 1 =>
    let prev := buildResSteps R M n
    let d : (prev.sub →₀ R) →ₗ[R] prev.carrier :=
      prev.sub.subtype.comp (Finsupp.linearCombination R (id : prev.sub → prev.sub))
    { carrier := prev.sub →₀ R
      acg := inferInstance
      mod := inferInstance
      proj := inferInstance
      sub := LinearMap.ker d }

private noncomputable def freeLeftRes (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] :
    LeftRes R M :=
  let steps := buildResSteps R M
  { obj := fun n => (steps n).carrier
    addCommGroup := fun n => (steps n).acg
    module := fun n => (steps n).mod
    projective := fun n => (steps n).proj
    d := fun n =>
      (steps n).sub.subtype.comp (Finsupp.linearCombination R (id : (steps n).sub → (steps n).sub))
    ε := Finsupp.linearCombination R (id : M → M)
    d_comp_d := fun n x => by
      have hmem : ((steps (n + 1)).sub.subtype (Finsupp.linearCombination R id x)) ∈ (steps (n + 1)).sub :=
        Subtype.coe_prop _
      exact hmem
    ε_comp_d := fun x => by
      have hmem : ((steps 0).sub.subtype (Finsupp.linearCombination R id x)) ∈ (steps 0).sub :=
        Subtype.coe_prop _
      exact hmem
    exact_zero := fun x hx => by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_id_surjective R (steps 0).sub ⟨x, hx⟩
      exact ⟨y, congr_arg Subtype.val hy⟩
    exact_succ := fun n x hx => by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_id_surjective R (steps (n + 1)).sub ⟨x, hx⟩
      exact ⟨y, congr_arg Subtype.val hy⟩
    ε_surj := Finsupp.linearCombination_id_surjective R M }

end ResolutionExistence

/-! ### Section 4: Comparison Theorem and Homology Isomorphism (`TorGroup`) -/

section ComparisonTheorem

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]

private lemma lift_step_zero (L₁ L₂ : LeftRes R M) (f : L₁.obj 0 →ₗ[R] L₂.obj 0)
    (hf : L₂.ε.comp f = L₁.ε) :
    ∃ g : L₁.obj 1 →ₗ[R] L₂.obj 1, L₂.d 0 ∘ₗ g = f ∘ₗ L₁.d 0 := by
  let K := LinearMap.ker L₂.ε
  let d0K : L₂.obj 1 →ₗ[R] K := LinearMap.codRestrict K (L₂.d 0) L₂.ε_comp_d
  have hd0K_surj : Function.Surjective d0K := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := L₂.exact_zero x hx
    exact ⟨y, Subtype.ext hy⟩
  let rhs : L₁.obj 1 →ₗ[R] K :=
    LinearMap.codRestrict K (f.comp (L₁.d 0)) (fun x => by
      change L₂.ε (f (L₁.d 0 x)) = 0
      have h := LinearMap.congr_fun hf (L₁.d 0 x)
      simpa [L₁.ε_comp_d] using h)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property d0K rhs hd0K_surj
  refine ⟨g, ?_⟩
  ext x
  exact congr_arg Subtype.val (LinearMap.congr_fun hg x)

private lemma lift_step_succ (L₁ L₂ : LeftRes R M) (k : ℕ)
    (fprev : L₁.obj k →ₗ[R] L₂.obj k) (f : L₁.obj (k + 1) →ₗ[R] L₂.obj (k + 1))
    (hf : L₂.d k ∘ₗ f = fprev ∘ₗ L₁.d k) :
    ∃ g : L₁.obj (k + 2) →ₗ[R] L₂.obj (k + 2), L₂.d (k + 1) ∘ₗ g = f ∘ₗ L₁.d (k + 1) := by
  let K := LinearMap.ker (L₂.d k)
  let dkK : L₂.obj (k + 2) →ₗ[R] K := LinearMap.codRestrict K (L₂.d (k + 1)) (L₂.d_comp_d k)
  have hdkK_surj : Function.Surjective dkK := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := L₂.exact_succ k x hx
    exact ⟨y, Subtype.ext hy⟩
  let rhs : L₁.obj (k + 2) →ₗ[R] K :=
    LinearMap.codRestrict K (f.comp (L₁.d (k + 1))) (fun x => by
      change L₂.d k (f (L₁.d (k + 1) x)) = 0
      have h := LinearMap.congr_fun hf (L₁.d (k + 1) x)
      simpa [L₁.d_comp_d] using h)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property dkK rhs hdkK_surj
  refine ⟨g, ?_⟩
  ext x
  exact congr_arg Subtype.val (LinearMap.congr_fun hg x)

private noncomputable def chainLiftStep (L₁ L₂ : LeftRes R M) (n : ℕ)
    (prev : { f : ∀ k, k ≤ n → L₁.obj k →ₗ[R] L₂.obj k //
      L₂.ε.comp (f 0 (Nat.zero_le n)) = L₁.ε ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n),
        L₂.d k ∘ₗ f (k + 1) hk = f k (Nat.le_of_succ_le hk) ∘ₗ L₁.d k }) :
    { f : ∀ k, k ≤ n + 1 → L₁.obj k →ₗ[R] L₂.obj k //
      L₂.ε.comp (f 0 (Nat.zero_le (n + 1))) = L₁.ε ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n + 1),
        L₂.d k ∘ₗ f (k + 1) hk = f k (Nat.le_of_succ_le hk) ∘ₗ L₁.d k } :=
  let hnext : ∃ f : L₁.obj (n + 1) →ₗ[R] L₂.obj (n + 1),
      L₂.d n ∘ₗ f = prev.1 n le_rfl ∘ₗ L₁.d n := by
    cases n with
    | zero => exact lift_step_zero L₁ L₂ (prev.1 0 le_rfl) prev.2.1
    | succ k =>
      exact lift_step_succ L₁ L₂ k (prev.1 k (Nat.le_succ k)) (prev.1 (k + 1) le_rfl)
        (prev.2.2 k le_rfl)
  let fn1 := Classical.choose hnext
  let hfn1 := Classical.choose_spec hnext
  ⟨fun k hk =>
    if h : k ≤ n then prev.1 k h
    else (show n + 1 = k by omega) ▸ fn1,
   ⟨by simpa only [Nat.zero_le, ↓reduceDIte] using prev.2.1,
    fun k hk => by
      by_cases hkn : k + 1 ≤ n
      · have hk0 : k ≤ n := Nat.le_of_succ_le hkn
        simpa only [hkn, hk0, ↓reduceDIte] using prev.2.2 k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        simpa only [hnot, le_rfl, ↓reduceDIte] using hfn1⟩⟩

private noncomputable def chainLiftPrefix (L₁ L₂ : LeftRes R M) :
    ∀ n : ℕ, { f : ∀ k, k ≤ n → L₁.obj k →ₗ[R] L₂.obj k //
      L₂.ε.comp (f 0 (Nat.zero_le n)) = L₁.ε ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n),
        L₂.d k ∘ₗ f (k + 1) hk = f k (Nat.le_of_succ_le hk) ∘ₗ L₁.d k }
  | 0 =>
    let h := Module.projective_lifting_property L₂.ε L₁.ε L₂.ε_surj
    ⟨fun _ hk => (Nat.eq_zero_of_le_zero hk).symm ▸ Classical.choose h,
     ⟨Classical.choose_spec h, fun _ hk => (Nat.not_succ_le_zero _ hk).elim⟩⟩
  | n + 1 => chainLiftStep L₁ L₂ n (chainLiftPrefix L₁ L₂ n)

private lemma chainLiftPrefix_agree (L₁ L₂ : LeftRes R M) :
    ∀ (n k : ℕ) (hk : k ≤ n),
      (chainLiftPrefix L₁ L₂ n).1 k hk = (chainLiftPrefix L₁ L₂ k).1 k le_rfl := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0; rfl
  | succ m ih =>
    intro k hk
    by_cases hkm : k ≤ m
    · change (if h : k ≤ m then (chainLiftPrefix L₁ L₂ m).1 k h else _) = _
      rw [dif_pos hkm]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; rfl

private lemma exists_chainLift (L₁ L₂ : LeftRes R M) :
    ∃ φ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n, IsChainLift R M L₁ L₂ φ := by
  refine ⟨fun n => (chainLiftPrefix L₁ L₂ n).1 n le_rfl, ?_, ?_⟩
  · intro n x
    have h := (chainLiftPrefix L₁ L₂ (n + 1)).2.2 n le_rfl
    rw [chainLiftPrefix_agree L₁ L₂ (n + 1) n (Nat.le_succ n)] at h
    exact (LinearMap.congr_fun h x).symm
  · intro x
    exact LinearMap.congr_fun (chainLiftPrefix L₁ L₂ 0).2.1 x

private lemma homotopy_step_zero (L₁ L₂ : LeftRes R M)
    (φ ψ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n)
    (hφ : IsChainLift R M L₁ L₂ φ) (hψ : IsChainLift R M L₁ L₂ ψ) :
    ∃ h0 : L₁.obj 0 →ₗ[R] L₂.obj 1, ∀ x, L₂.d 0 (h0 x) = φ 0 x - ψ 0 x := by
  let K := LinearMap.ker L₂.ε
  let d0K : L₂.obj 1 →ₗ[R] K := LinearMap.codRestrict K (L₂.d 0) L₂.ε_comp_d
  have hd0K_surj : Function.Surjective d0K := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := L₂.exact_zero x hx
    exact ⟨y, Subtype.ext hy⟩
  let diff : L₁.obj 0 →ₗ[R] K :=
    LinearMap.codRestrict K (φ 0 - ψ 0) (fun x => by
      change L₂.ε (φ 0 x - ψ 0 x) = 0
      rw [map_sub, hφ.comm_ε, hψ.comm_ε, sub_self])
  obtain ⟨h0, hh0⟩ := Module.projective_lifting_property d0K diff hd0K_surj
  exact ⟨h0, fun x => congr_arg Subtype.val (LinearMap.congr_fun hh0 x)⟩

private lemma homotopy_step_succ (L₁ L₂ : LeftRes R M)
    (φ ψ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n)
    (n : ℕ) (hn : L₁.obj n →ₗ[R] L₂.obj (n + 1))
    (hker : ∀ x, L₂.d n (φ (n + 1) x - ψ (n + 1) x - hn (L₁.d n x)) = 0) :
    ∃ hsucc : L₁.obj (n + 1) →ₗ[R] L₂.obj (n + 2),
      ∀ x, L₂.d (n + 1) (hsucc x) + hn (L₁.d n x) = φ (n + 1) x - ψ (n + 1) x := by
  let K := LinearMap.ker (L₂.d n)
  let dnK : L₂.obj (n + 2) →ₗ[R] K := LinearMap.codRestrict K (L₂.d (n + 1)) (L₂.d_comp_d n)
  have hdnK_surj : Function.Surjective dnK := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := L₂.exact_succ n x hx
    exact ⟨y, Subtype.ext hy⟩
  let rhs : L₁.obj (n + 1) →ₗ[R] K :=
    LinearMap.codRestrict K (φ (n + 1) - ψ (n + 1) - hn.comp (L₁.d n)) hker
  obtain ⟨hsucc, hhsucc⟩ := Module.projective_lifting_property dnK rhs hdnK_surj
  refine ⟨hsucc, fun x => ?_⟩
  have hval := congr_arg Subtype.val (LinearMap.congr_fun hhsucc x)
  change L₂.d (n + 1) (hsucc x) = φ (n + 1) x - ψ (n + 1) x - hn (L₁.d n x) at hval
  rw [hval, sub_add_cancel]

private noncomputable def chainHomotopyStep (L₁ L₂ : LeftRes R M)
    (φ ψ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n)
    (hφ : IsChainLift R M L₁ L₂ φ) (hψ : IsChainLift R M L₁ L₂ ψ) (n : ℕ)
    (prev : { h : ∀ k, k ≤ n → L₁.obj k →ₗ[R] L₂.obj (k + 1) //
      (∀ x, L₂.d 0 (h 0 (Nat.zero_le n) x) = φ 0 x - ψ 0 x) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n) (x : L₁.obj (k + 1)),
        L₂.d (k + 1) (h (k + 1) hk x) + h k (Nat.le_of_succ_le hk) (L₁.d k x) =
          φ (k + 1) x - ψ (k + 1) x) }) :
    { h : ∀ k, k ≤ n + 1 → L₁.obj k →ₗ[R] L₂.obj (k + 1) //
      (∀ x, L₂.d 0 (h 0 (Nat.zero_le (n + 1)) x) = φ 0 x - ψ 0 x) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n + 1) (x : L₁.obj (k + 1)),
        L₂.d (k + 1) (h (k + 1) hk x) + h k (Nat.le_of_succ_le hk) (L₁.d k x) =
          φ (k + 1) x - ψ (k + 1) x) } :=
  have hker : ∀ x, L₂.d n (φ (n + 1) x - ψ (n + 1) x - prev.1 n le_rfl (L₁.d n x)) = 0 := by
    cases n with
    | zero =>
      intro x
      rw [map_sub, map_sub, ← hφ.comm_d 0 x, ← hψ.comm_d 0 x, prev.2.1 (L₁.d 0 x)]
      abel
    | succ k =>
      intro x
      rw [map_sub, map_sub, ← hφ.comm_d (k + 1) x, ← hψ.comm_d (k + 1) x]
      have hp := prev.2.2 k le_rfl (L₁.d (k + 1) x)
      rw [L₁.d_comp_d k x, map_zero, add_zero] at hp
      rw [hp]
      abel
  let hnext := homotopy_step_succ L₁ L₂ φ ψ n (prev.1 n le_rfl) hker
  let hn1 := Classical.choose hnext
  let hhn1 := Classical.choose_spec hnext
  ⟨fun k hk =>
    if h : k ≤ n then prev.1 k h
    else (show n + 1 = k by omega) ▸ hn1,
   ⟨fun x => by simpa only [Nat.zero_le, ↓reduceDIte] using prev.2.1 x,
    fun k hk x => by
      by_cases hkn : k + 1 ≤ n
      · have hk0 : k ≤ n := Nat.le_of_succ_le hkn
        simpa only [hkn, hk0, ↓reduceDIte] using prev.2.2 k hkn x
      · have hkeq : k = n := by omega
        subst hkeq
        have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        simpa only [hnot, le_rfl, ↓reduceDIte] using hhn1 x⟩⟩

private noncomputable def chainHomotopyPrefix (L₁ L₂ : LeftRes R M)
    (φ ψ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n)
    (hφ : IsChainLift R M L₁ L₂ φ) (hψ : IsChainLift R M L₁ L₂ ψ) :
    ∀ n : ℕ, { h : ∀ k, k ≤ n → L₁.obj k →ₗ[R] L₂.obj (k + 1) //
      (∀ x, L₂.d 0 (h 0 (Nat.zero_le n) x) = φ 0 x - ψ 0 x) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n) (x : L₁.obj (k + 1)),
        L₂.d (k + 1) (h (k + 1) hk x) + h k (Nat.le_of_succ_le hk) (L₁.d k x) =
          φ (k + 1) x - ψ (k + 1) x) }
  | 0 =>
    let h0 := homotopy_step_zero L₁ L₂ φ ψ hφ hψ
    ⟨fun _ hk => (Nat.eq_zero_of_le_zero hk).symm ▸ Classical.choose h0,
     ⟨Classical.choose_spec h0, fun _ hk => (Nat.not_succ_le_zero _ hk).elim⟩⟩
  | n + 1 => chainHomotopyStep L₁ L₂ φ ψ hφ hψ n (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ n)

private lemma chainHomotopyPrefix_agree (L₁ L₂ : LeftRes R M)
    (φ ψ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n)
    (hφ : IsChainLift R M L₁ L₂ φ) (hψ : IsChainLift R M L₁ L₂ ψ) :
    ∀ (n k : ℕ) (hk : k ≤ n),
      (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ n).1 k hk =
        (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ k).1 k le_rfl := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0; rfl
  | succ m ih =>
    intro k hk
    by_cases hkm : k ≤ m
    · change (if h : k ≤ m then (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ m).1 k h else _) = _
      rw [dif_pos hkm]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; rfl

private lemma exists_chainHomotopy (L₁ L₂ : LeftRes R M)
    (φ ψ : ∀ n, L₁.obj n →ₗ[R] L₂.obj n)
    (hφ : IsChainLift R M L₁ L₂ φ) (hψ : IsChainLift R M L₁ L₂ ψ) :
    ∃ h : ∀ n, L₁.obj n →ₗ[R] L₂.obj (n + 1),
      (∀ x, L₂.d 0 (h 0 x) = φ 0 x - ψ 0 x) ∧
      (∀ n x, L₂.d (n + 1) (h (n + 1) x) + h n (L₁.d n x) = φ (n + 1) x - ψ (n + 1) x) := by
  refine ⟨fun n => (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ n).1 n le_rfl,
    (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ 0).2.1, ?_⟩
  intro n x
  have h := (chainHomotopyPrefix L₁ L₂ φ ψ hφ hψ (n + 1)).2.2 n le_rfl x
  rw [chainHomotopyPrefix_agree L₁ L₂ φ ψ hφ hψ (n + 1) n (Nat.le_succ n)] at h
  exact h

end ComparisonTheorem

section TorFunctor

variable {S : Type} [Ring S] {N : Type} [AddCommGroup N] [Module Sᵐᵒᵖ N]
variable {M : Type} [AddCommGroup M] [Module S M]

private lemma dN_eq_tensorMapRight (L : LeftRes S M)
    (dN : ∀ n, BalancedTensor S N (L.obj (n + 1)) →+ BalancedTensor S N (L.obj n))
    (hdN : ∀ n x y, dN n (tmul S N (L.obj (n + 1)) x y) = tmul S N (L.obj n) x (L.d n y))
    (n : ℕ) :
    dN n = tensorMapRight (S := S) (N := N) (L.d n) := by
  apply balanced_hom_ext
  intro x y
  rw [hdN, tensorMapRight_tmul]

private lemma εN_eq_tensorMapRight (L : LeftRes S M)
    (εN : BalancedTensor S N (L.obj 0) →+ BalancedTensor S N M)
    (hεN : ∀ x y, εN (tmul S N (L.obj 0) x y) = tmul S N M x (L.ε y)) :
    εN = tensorMapRight (S := S) (N := N) L.ε := by
  apply balanced_hom_ext
  intro x y
  rw [hεN, tensorMapRight_tmul]

/-- Induced homomorphism on `TorGroup` from any `S`-linear chain lift `φ : L₁ → L₂`. -/
private noncomputable def torMap {L₁ L₂ : LeftRes S M}
    (dN₁ : ∀ n, BalancedTensor S N (L₁.obj (n + 1)) →+ BalancedTensor S N (L₁.obj n))
    (hdN₁ : ∀ n x y, dN₁ n (tmul S N (L₁.obj (n + 1)) x y) = tmul S N (L₁.obj n) x (L₁.d n y))
    (dN₂ : ∀ n, BalancedTensor S N (L₂.obj (n + 1)) →+ BalancedTensor S N (L₂.obj n))
    (hdN₂ : ∀ n x y, dN₂ n (tmul S N (L₂.obj (n + 1)) x y) = tmul S N (L₂.obj n) x (L₂.d n y))
    (φ : ∀ n, L₁.obj n →ₗ[S] L₂.obj n) (hφ : IsChainLift S M L₁ L₂ φ) (n : ℕ) :
    TorGroup S N M L₁ dN₁ n →+ TorGroup S N M L₂ dN₂ n := by
  have hcomm : ∀ k, (tensorMapRight (S := S) (N := N) (φ k)).comp (dN₁ k) =
      (dN₂ k).comp (tensorMapRight (S := S) (N := N) (φ (k + 1))) := by
    intro k
    rw [dN_eq_tensorMapRight L₁ dN₁ hdN₁ k, dN_eq_tensorMapRight L₂ dN₂ hdN₂ k,
      ← tensorMapRight_comp, ← tensorMapRight_comp]
    congr 1
    ext x
    exact hφ.comm_d k x
  let mapCyc : TensorCycles S N M L₁ dN₁ n →+ TensorCycles S N M L₂ dN₂ n :=
    { toFun := fun z =>
        ⟨tensorMapRight (S := S) (N := N) (φ n) z.1, by
          cases n with
          | zero => trivial
          | succ k =>
            change dN₂ k (tensorMapRight (S := S) (N := N) (φ (k + 1)) z.1) = 0
            have hc := DFunLike.congr_fun (hcomm k) z.1
            have hz : dN₁ k z.1 = 0 := z.2
            simp only [AddMonoidHom.comp_apply, hz, map_zero] at hc
            exact hc.symm⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  refine QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp mapCyc) ?_
  intro z hz
  change QuotientAddGroup.mk (mapCyc z) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  change (mapCyc z).1 ∈ (dN₂ n).range
  rcases hz with ⟨u, hu⟩
  refine ⟨tensorMapRight (S := S) (N := N) (φ (n + 1)) u, ?_⟩
  have hc := DFunLike.congr_fun (hcomm n) u
  simp only [AddMonoidHom.comp_apply, hu] at hc
  exact hc.symm

private lemma torMap_mk {L₁ L₂ : LeftRes S M}
    (dN₁ hdN₁ dN₂ hdN₂) (φ : ∀ n, L₁.obj n →ₗ[S] L₂.obj n) (hφ : IsChainLift S M L₁ L₂ φ)
    (n : ℕ) (z : TensorCycles S N M L₁ dN₁ n) (w : TensorCycles S N M L₂ dN₂ n)
    (hw : tensorMapRight (S := S) (N := N) (φ n) z.1 = w.1) :
    torMap dN₁ hdN₁ dN₂ hdN₂ φ hφ n (QuotientAddGroup.mk z) = QuotientAddGroup.mk w := by
  change QuotientAddGroup.mk ⟨tensorMapRight (S := S) (N := N) (φ n) z.1, _⟩ = QuotientAddGroup.mk w
  congr 1
  exact Subtype.ext hw

private lemma torMap_id (L : LeftRes S M) (dN hdN) (n : ℕ) :
    torMap (S := S) (N := N) (M := M) (L₁ := L) (L₂ := L) dN hdN dN hdN
      (fun _ => LinearMap.id) ⟨fun _ _ => rfl, fun _ => rfl⟩ n = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    apply torMap_mk
    simp [tensorMapRight_id]

private lemma torMap_comp {L₁ L₂ L₃ : LeftRes S M}
    (dN₁ hdN₁ dN₂ hdN₂ dN₃ hdN₃)
    (φ : ∀ n, L₁.obj n →ₗ[S] L₂.obj n) (hφ : IsChainLift S M L₁ L₂ φ)
    (ψ : ∀ n, L₂.obj n →ₗ[S] L₃.obj n) (hψ : IsChainLift S M L₂ L₃ ψ) (n : ℕ) :
    torMap (S := S) (N := N) dN₁ hdN₁ dN₃ hdN₃ (fun k => (ψ k).comp (φ k))
      ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ.comm_d, hψ.comm_d],
       fun x => by rw [LinearMap.comp_apply, hψ.comm_ε, hφ.comm_ε]⟩ n =
    (torMap (S := S) (N := N) dN₂ hdN₂ dN₃ hdN₃ ψ hψ n).comp
      (torMap (S := S) (N := N) dN₁ hdN₁ dN₂ hdN₂ φ hφ n) := by
  apply AddMonoidHom.ext
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    have hcomm : ∀ k, (tensorMapRight (S := S) (N := N) (φ k)).comp (dN₁ k) =
        (dN₂ k).comp (tensorMapRight (S := S) (N := N) (φ (k + 1))) := by
      intro k
      rw [dN_eq_tensorMapRight L₁ dN₁ hdN₁ k, dN_eq_tensorMapRight L₂ dN₂ hdN₂ k,
        ← tensorMapRight_comp, ← tensorMapRight_comp]
      congr 1; ext x; exact hφ.comm_d k x
    let w₂ : TensorCycles S N M L₂ dN₂ n :=
      ⟨tensorMapRight (S := S) (N := N) (φ n) z.1, by
        cases n with
        | zero => trivial
        | succ k =>
          change dN₂ k (tensorMapRight (S := S) (N := N) (φ (k + 1)) z.1) = 0
          have hc := DFunLike.congr_fun (hcomm k) z.1
          have hz : dN₁ k z.1 = 0 := z.2
          simp only [AddMonoidHom.comp_apply, hz, map_zero] at hc
          exact hc.symm⟩
    let w₃ : TensorCycles S N M L₃ dN₃ n :=
      ⟨tensorMapRight (S := S) (N := N) ((ψ n).comp (φ n)) z.1, by
        cases n with
        | zero => trivial
        | succ k =>
          change dN₃ k (tensorMapRight (S := S) (N := N) ((ψ (k + 1)).comp (φ (k + 1))) z.1) = 0
          rw [dN_eq_tensorMapRight L₃ dN₃ hdN₃ k, ← AddMonoidHom.comp_apply, ← tensorMapRight_comp]
          have h1 : (L₃.d k).comp ((ψ (k + 1)).comp (φ (k + 1))) =
              ((ψ k).comp (φ k)).comp (L₁.d k) := by
            ext x; simp [hφ.comm_d, hψ.comm_d]
          rw [h1, tensorMapRight_comp, AddMonoidHom.comp_apply, ← dN_eq_tensorMapRight L₁ dN₁ hdN₁ k]
          have hz : dN₁ k z.1 = 0 := z.2
          simp [hz]⟩
    have hw₃ : tensorMapRight (S := S) (N := N) (ψ n) w₂.1 = w₃.1 := by
      change tensorMapRight (S := S) (N := N) (ψ n) (tensorMapRight (S := S) (N := N) (φ n) z.1) =
        tensorMapRight (S := S) (N := N) ((ψ n).comp (φ n)) z.1
      rw [tensorMapRight_comp]
      rfl
    have hL := torMap_mk dN₁ hdN₁ dN₃ hdN₃ (fun k => (ψ k).comp (φ k))
      ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ.comm_d, hψ.comm_d],
       fun x => by rw [LinearMap.comp_apply, hψ.comm_ε, hφ.comm_ε]⟩ n z w₃ rfl
    have hR1 := torMap_mk dN₁ hdN₁ dN₂ hdN₂ φ hφ n z w₂ rfl
    have hR2 := torMap_mk dN₂ hdN₂ dN₃ hdN₃ ψ hψ n w₂ w₃ hw₃
    rw [hL, AddMonoidHom.comp_apply, hR1, hR2]

private lemma torMap_eq_of_lift {L₁ L₂ : LeftRes S M}
    (dN₁ hdN₁ dN₂ hdN₂)
    (φ ψ : ∀ n, L₁.obj n →ₗ[S] L₂.obj n)
    (hφ : IsChainLift S M L₁ L₂ φ) (hψ : IsChainLift S M L₁ L₂ ψ) (n : ℕ) :
    torMap (S := S) (N := N) dN₁ hdN₁ dN₂ hdN₂ φ hφ n =
      torMap (S := S) (N := N) dN₁ hdN₁ dN₂ hdN₂ ψ hψ n := by
  obtain ⟨h, hh0, hhs⟩ := exists_chainHomotopy L₁ L₂ φ ψ hφ hψ
  apply AddMonoidHom.ext
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    apply QuotientAddGroup.eq.mpr
    change (-(tensorMapRight (S := S) (N := N) (φ n) z.1) +
      tensorMapRight (S := S) (N := N) (ψ n) z.1) ∈ (dN₂ n).range
    cases n with
    | zero =>
      refine ⟨-(tensorMapRight (S := S) (N := N) (h 0) z.1), ?_⟩
      rw [map_neg, dN_eq_tensorMapRight L₂ dN₂ hdN₂ 0, ← AddMonoidHom.comp_apply,
        ← tensorMapRight_comp]
      have heq : (L₂.d 0).comp (h 0) = φ 0 - ψ 0 := LinearMap.ext hh0
      rw [heq, tensorMapRight_sub, AddMonoidHom.sub_apply]
      abel
    | succ k =>
      refine ⟨-(tensorMapRight (S := S) (N := N) (h (k + 1)) z.1), ?_⟩
      rw [map_neg, dN_eq_tensorMapRight L₂ dN₂ hdN₂ (k + 1), ← AddMonoidHom.comp_apply,
        ← tensorMapRight_comp]
      have heq : (L₂.d (k + 1)).comp (h (k + 1)) + (h k).comp (L₁.d k) = φ (k + 1) - ψ (k + 1) :=
        LinearMap.ext (hhs k)
      have h1 := DFunLike.congr_fun (congr_arg (tensorMapRight (S := S) (N := N)) heq) z.1
      rw [tensorMapRight_add, tensorMapRight_sub, AddMonoidHom.add_apply,
        tensorMapRight_comp (h k) (L₁.d k), AddMonoidHom.comp_apply,
        ← dN_eq_tensorMapRight L₁ dN₁ hdN₁ k] at h1
      have hz : dN₁ k z.1 = 0 := z.2
      simp only [AddMonoidHom.sub_apply, hz, map_zero, add_zero] at h1
      rw [h1]
      abel

private noncomputable def torEquiv {L₁ L₂ : LeftRes S M}
    (dN₁ : ∀ n, BalancedTensor S N (L₁.obj (n + 1)) →+ BalancedTensor S N (L₁.obj n))
    (hdN₁ : ∀ n x y, dN₁ n (tmul S N (L₁.obj (n + 1)) x y) = tmul S N (L₁.obj n) x (L₁.d n y))
    (dN₂ : ∀ n, BalancedTensor S N (L₂.obj (n + 1)) →+ BalancedTensor S N (L₂.obj n))
    (hdN₂ : ∀ n x y, dN₂ n (tmul S N (L₂.obj (n + 1)) x y) = tmul S N (L₂.obj n) x (L₂.d n y))
    (n : ℕ) :
    TorGroup S N M L₁ dN₁ n ≃+ TorGroup S N M L₂ dN₂ n :=
  let φ := Classical.choose (exists_chainLift L₁ L₂)
  let hφ := Classical.choose_spec (exists_chainLift L₁ L₂)
  let ψ := Classical.choose (exists_chainLift L₂ L₁)
  let hψ := Classical.choose_spec (exists_chainLift L₂ L₁)
  { toFun := torMap dN₁ hdN₁ dN₂ hdN₂ φ hφ n
    invFun := torMap dN₂ hdN₂ dN₁ hdN₁ ψ hψ n
    left_inv := fun c => by
      have hcomp := (torMap_comp (S := S) (N := N) dN₁ hdN₁ dN₂ hdN₂ dN₁ hdN₁ φ hφ ψ hψ n).symm
      have hid := torMap_eq_of_lift (S := S) (N := N) dN₁ hdN₁ dN₁ hdN₁
        (fun k => (ψ k).comp (φ k)) (fun _ => LinearMap.id)
        ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ.comm_d, hψ.comm_d],
         fun x => by rw [LinearMap.comp_apply, hψ.comm_ε, hφ.comm_ε]⟩
        ⟨fun _ _ => rfl, fun _ => rfl⟩ n
      rw [torMap_id] at hid
      exact DFunLike.congr_fun (hcomp.trans hid) c
    right_inv := fun c => by
      have hcomp := (torMap_comp (S := S) (N := N) dN₂ hdN₂ dN₁ hdN₁ dN₂ hdN₂ ψ hψ φ hφ n).symm
      have hid := torMap_eq_of_lift (S := S) (N := N) dN₂ hdN₂ dN₂ hdN₂
        (fun k => (φ k).comp (ψ k)) (fun _ => LinearMap.id)
        ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ.comm_d, hφ.comm_d],
         fun x => by rw [LinearMap.comp_apply, hφ.comm_ε, hψ.comm_ε]⟩
        ⟨fun _ _ => rfl, fun _ => rfl⟩ n
      rw [torMap_id] at hid
      exact DFunLike.congr_fun (hcomp.trans hid) c
    map_add' := map_add _ }

private lemma torEquiv_eq_torMap {L₁ L₂ : LeftRes S M}
    (dN₁ hdN₁ dN₂ hdN₂) (φ : ∀ n, L₁.obj n →ₗ[S] L₂.obj n) (hφ : IsChainLift S M L₁ L₂ φ)
    (n : ℕ) (c : TorGroup S N M L₁ dN₁ n) :
    torEquiv dN₁ hdN₁ dN₂ hdN₂ n c = torMap dN₁ hdN₁ dN₂ hdN₂ φ hφ n c :=
  DFunLike.congr_fun
    (torMap_eq_of_lift dN₁ hdN₁ dN₂ hdN₂
      (Classical.choose (exists_chainLift L₁ L₂)) φ
      (Classical.choose_spec (exists_chainLift L₁ L₂)) hφ n) c

/-- Degree-0 isomorphism `H_0(N ⊗_S L_•) ≃+ N ⊗_S M` induced by `εN`. -/
private noncomputable def torZeroEquiv (L : LeftRes S M)
    (dN : ∀ n, BalancedTensor S N (L.obj (n + 1)) →+ BalancedTensor S N (L.obj n))
    (hdN : ∀ n x y, dN n (tmul S N (L.obj (n + 1)) x y) = tmul S N (L.obj n) x (L.d n y))
    (εN : BalancedTensor S N (L.obj 0) →+ BalancedTensor S N M)
    (hεN : ∀ x y, εN (tmul S N (L.obj 0) x y) = tmul S N M x (L.ε y)) :
    TorGroup S N M L dN 0 ≃+ BalancedTensor S N M := by
  let toFun : TorGroup S N M L dN 0 →+ BalancedTensor S N M :=
    QuotientAddGroup.lift _ (εN.comp (TensorCycles S N M L dN 0).subtype) (by
      intro z hz
      change z.1 ∈ (dN 0).range at hz
      rcases hz with ⟨u, hu⟩
      change εN z.1 = 0
      rw [← hu, εN_eq_tensorMapRight L εN hεN, dN_eq_tensorMapRight L dN hdN 0,
        ← AddMonoidHom.comp_apply, ← tensorMapRight_comp]
      have h0 : L.ε.comp (L.d 0) = 0 := LinearMap.ext L.ε_comp_d
      rw [h0, tensorMapRight_zero, AddMonoidHom.zero_apply])
  have hmk_eq : ∀ (x : N) (y₁ y₂ : L.obj 0), L.ε y₁ = L.ε y₂ →
      (QuotientAddGroup.mk ⟨tmul S N (L.obj 0) x y₁, trivial⟩ : TorGroup S N M L dN 0) =
      QuotientAddGroup.mk ⟨tmul S N (L.obj 0) x y₂, trivial⟩ := by
    intro x y₁ y₂ h
    apply QuotientAddGroup.eq.mpr
    have hker : L.ε (y₂ - y₁) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨u, hu⟩ := L.exact_zero (y₂ - y₁) hker
    refine ⟨tmul S N (L.obj 1) x u, ?_⟩
    rw [hdN 0 x u, hu, tmul_sub_right]
    change tmul S N (L.obj 0) x y₂ - tmul S N (L.obj 0) x y₁ =
      -tmul S N (L.obj 0) x y₁ + tmul S N (L.obj 0) x y₂
    abel
  let sec : M → L.obj 0 := fun m => Classical.choose (L.ε_surj m)
  have hsec : ∀ m, L.ε (sec m) = m := fun m => Classical.choose_spec (L.ε_surj m)
  let mk0 : BalancedTensor S N (L.obj 0) → TorGroup S N M L dN 0 :=
    fun t => QuotientAddGroup.mk (⟨t, trivial⟩ : TensorCycles S N M L dN 0)
  let invFun : BalancedTensor S N M →+ TorGroup S N M L dN 0 :=
    balancedLift (fun x m => mk0 (tmul S N (L.obj 0) x (sec m)))
      (fun x₁ x₂ m => by
        dsimp only [mk0]
        rw [tmul_add_left]
        rfl)
      (fun x m₁ m₂ => by
        dsimp only [mk0]
        rw [← QuotientAddGroup.mk_add]
        change QuotientAddGroup.mk (⟨tmul S N (L.obj 0) x (sec (m₁ + m₂)), trivial⟩ :
            TensorCycles S N M L dN 0) =
          QuotientAddGroup.mk (⟨tmul S N (L.obj 0) x (sec m₁) + tmul S N (L.obj 0) x (sec m₂), trivial⟩ :
            TensorCycles S N M L dN 0)
        rw [← tmul_add_right]
        apply hmk_eq
        rw [map_add, hsec, hsec, hsec])
      (fun s x m => by
        dsimp only [mk0]
        rw [tmul_smul]
        apply hmk_eq
        rw [map_smul, hsec, hsec])
  let toCyc : BalancedTensor S N (L.obj 0) →+ TensorCycles S N M L dN 0 :=
    { toFun := fun t => ⟨t, trivial⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun c => by
        induction c using QuotientAddGroup.induction_on with
        | H z =>
          rcases z with ⟨z, _⟩
          have hcomp : invFun.comp εN = (QuotientAddGroup.mk' _).comp toCyc := by
            apply balanced_hom_ext
            intro x y
            simp only [AddMonoidHom.comp_apply, hεN, invFun, balancedLift_tmul, toCyc, mk0,
              AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.mk'_apply]
            exact hmk_eq x (sec (L.ε y)) y (hsec (L.ε y))
          exact DFunLike.congr_fun hcomp z
      right_inv := fun t => by
        have hcomp : toFun.comp invFun = AddMonoidHom.id _ := by
          apply balanced_hom_ext
          intro x m
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, invFun, balancedLift_tmul, mk0]
          change εN (tmul S N (L.obj 0) x (sec m)) = tmul S N M x m
          rw [hεN, hsec]
        exact DFunLike.congr_fun hcomp t
      map_add' := map_add toFun }

end TorFunctor

/-! ### Section 5: Chain-Level Diagonal `Λ`-Action on `SΛ`-Resolutions -/

section DiagonalAction

variable {S : Type} [Ring S] {Λ : Type} [Group Λ] [MulSemiringAction Λ S]
variable {N : Type} [AddCommGroup N] [Module (SkewMonoidAlgebra S Λ)ᵐᵒᵖ N]

/-- Diagonal `Λ`-action on `N ⊗_S M` for a right `SΛ`-module `N` and left `SΛ`-module `M`. -/
private noncomputable def diagTensorMap (M : Type) [AddCommGroup M]
    [Module (SkewMonoidAlgebra S Λ) M] (g : Λ) :
    letI : Module Sᵐᵒᵖ N :=
      Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S M :=
      Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    BalancedTensor S N M →+ BalancedTensor S N M :=
  letI : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S M :=
    Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  balancedLift
    (fun x m => tmul S N M (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
      (SkewMonoidAlgebra.single g (1 : S) • m))
    (fun x₁ x₂ m => by rw [smul_add, tmul_add_left])
    (fun x m₁ m₂ => by rw [smul_add, tmul_add_right])
    (fun s x m => by
      have hL : op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • (op s • x) =
          op (g • s) • (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x) := by
        change op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) •
            (op (SkewMonoidAlgebra.single (1 : Λ) s) • x) =
          op (SkewMonoidAlgebra.single (1 : Λ) (g • s)) •
            (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
        rw [smul_smul, smul_smul, ← op_mul, ← op_mul, single_one_mul_single_inv]
      have hR : SkewMonoidAlgebra.single g (1 : S) • (s • m) =
          (g • s) • (SkewMonoidAlgebra.single g (1 : S) • m) := by
        change SkewMonoidAlgebra.single g (1 : S) • (SkewMonoidAlgebra.single (1 : Λ) s • m) =
          SkewMonoidAlgebra.single (1 : Λ) (g • s) • (SkewMonoidAlgebra.single g (1 : S) • m)
        rw [smul_smul, smul_smul, single_mul_single_one]
      rw [hL, hR, tmul_smul])

private lemma diagTensorMap_tmul (M : Type) [AddCommGroup M]
    [Module (SkewMonoidAlgebra S Λ) M] (g : Λ) (x : N) (m : M) :
    letI : Module Sᵐᵒᵖ N :=
      Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S M :=
      Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    diagTensorMap (S := S) (Λ := Λ) (N := N) M g (tmul S N M x m) =
      tmul S N M (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
        (SkewMonoidAlgebra.single g (1 : S) • m) := by
  let _ : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S M :=
    Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  exact balancedLift_tmul (S := S) (N := N) (M := M) _ _ _ _ x m

private lemma diagTensorMap_one (M : Type) [AddCommGroup M]
    [Module (SkewMonoidAlgebra S Λ) M] :
    diagTensorMap (S := S) (Λ := Λ) (N := N) M 1 = AddMonoidHom.id _ := by
  let _ : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S M :=
    Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  apply balanced_hom_ext
  intro x m
  rw [diagTensorMap_tmul]
  simp [SkewMonoidAlgebra.single_one_one]

private lemma diagTensorMap_mul (M : Type) [AddCommGroup M]
    [Module (SkewMonoidAlgebra S Λ) M] (g₁ g₂ : Λ) :
    diagTensorMap (S := S) (Λ := Λ) (N := N) M (g₁ * g₂) =
      (diagTensorMap (S := S) (Λ := Λ) (N := N) M g₁).comp
        (diagTensorMap (S := S) (Λ := Λ) (N := N) M g₂) := by
  let _ : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S M :=
    Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  apply balanced_hom_ext
  intro x m
  simp only [AddMonoidHom.comp_apply, diagTensorMap_tmul, smul_smul, ← op_mul,
    SkewMonoidAlgebra.single_mul_single, mul_inv_rev, mul_one, smul_one]

private lemma diagTensorMap_comm_linear {M₁ M₂ : Type} [AddCommGroup M₁]
    [Module (SkewMonoidAlgebra S Λ) M₁] [AddCommGroup M₂]
    [Module (SkewMonoidAlgebra S Λ) M₂] (f : M₁ →ₗ[SkewMonoidAlgebra S Λ] M₂) (g : Λ) :
    letI : Module Sᵐᵒᵖ N :=
      Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S M₁ :=
      Module.compHom M₁ (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    letI : Module S M₂ :=
      Module.compHom M₂ (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    let fS : M₁ →ₗ[S] M₂ :=
      { toFun := f, map_add' := f.map_add',
        map_smul' := fun s m => f.map_smul' (SkewMonoidAlgebra.singleOneRingHom s) m }
    (diagTensorMap (S := S) (Λ := Λ) (N := N) M₂ g).comp (tensorMapRight (S := S) (N := N) fS) =
      (tensorMapRight (S := S) (N := N) fS).comp (diagTensorMap (S := S) (Λ := Λ) (N := N) M₁ g) := by
  let _ : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S M₁ :=
    Module.compHom M₁ (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  let _ : Module S M₂ :=
    Module.compHom M₂ (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  apply balanced_hom_ext
  intro x m
  simp only [AddMonoidHom.comp_apply, tensorMapRight_tmul, diagTensorMap_tmul]
  change tmul S N M₂ (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
      (SkewMonoidAlgebra.single g (1 : S) • f m) =
    tmul S N M₂ (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
      (f (SkewMonoidAlgebra.single g (1 : S) • m))
  rw [map_smul]

/-- Chain-level `DistribMulAction Λ` on `TorGroup` for a restricted `SΛ`-projective resolution `P`. -/
private noncomputable abbrev chainAct {M : Type} [AddCommGroup M]
    [Module (SkewMonoidAlgebra S Λ) M]
    (P : LeftRes (SkewMonoidAlgebra S Λ) M)
    (hproj : ∀ n, @Module.Projective S _ (P.obj n) _
      (Module.compHom (P.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))))
    (dNP : letI : Module Sᵐᵒᵖ N :=
        Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
      letI : Module S M :=
        Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
      ∀ n, BalancedTensor S N ((restrictRes S Λ M P hproj).obj (n + 1)) →+
        BalancedTensor S N ((restrictRes S Λ M P hproj).obj n))
    (hdNP : letI : Module Sᵐᵒᵖ N :=
        Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
      letI : Module S M :=
        Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
      ∀ n x y, dNP n (tmul S N ((restrictRes S Λ M P hproj).obj (n + 1)) x y) =
        tmul S N ((restrictRes S Λ M P hproj).obj n) x ((restrictRes S Λ M P hproj).d n y))
    (n : ℕ) :
    letI : Module Sᵐᵒᵖ N :=
      Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S M :=
      Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    DistribMulAction Λ (TorGroup S N M (restrictRes S Λ M P hproj) dNP n) := by
  letI : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S M :=
    Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  let LP := restrictRes S Λ M P hproj
  have hcomm : ∀ g k,
      (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj k) g).comp (dNP k) =
      (dNP k).comp (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj (k + 1)) g) := by
    intro g k
    rw [dN_eq_tensorMapRight LP dNP hdNP k]
    exact diagTensorMap_comm_linear (S := S) (Λ := Λ) (N := N) (P.d k) g
  let mapCyc : Λ → TensorCycles S N M LP dNP n →+ TensorCycles S N M LP dNP n := fun g =>
    { toFun := fun z =>
        ⟨diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) g z.1, by
          cases n with
          | zero => trivial
          | succ k =>
            change dNP k (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj (k + 1)) g z.1) = 0
            have hc := DFunLike.congr_fun (hcomm g k) z.1
            have hz : dNP k z.1 = 0 := z.2
            exact hc.symm.trans
              ((congr_arg (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj k) g) hz).trans
                (map_zero _))⟩
      map_zero' := by ext; exact map_zero _
      map_add' := fun a b => by ext; exact map_add _ a.1 b.1 }
  let actHom : Λ → TorGroup S N M LP dNP n →+ TorGroup S N M LP dNP n := fun g =>
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (mapCyc g)) (by
      intro z hz
      change QuotientAddGroup.mk (mapCyc g z) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      change (mapCyc g z).1 ∈ (dNP n).range
      rcases hz with ⟨u, hu⟩
      refine ⟨diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj (n + 1)) g u, ?_⟩
      have hc := DFunLike.congr_fun (hcomm g n) u
      exact hc.symm.trans
        (congr_arg (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) g) hu))
  exact
    { smul := fun g c => actHom g c
      one_smul := fun c => by
        induction c using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk (mapCyc 1 z) = QuotientAddGroup.mk z
          congr 1; apply Subtype.ext
          change diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) 1 z.1 = z.1
          rw [diagTensorMap_one]; rfl
      mul_smul := fun g₁ g₂ c => by
        induction c using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk (mapCyc (g₁ * g₂) z) =
            QuotientAddGroup.mk (mapCyc g₁ (mapCyc g₂ z))
          congr 1; apply Subtype.ext
          change diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) (g₁ * g₂) z.1 =
            diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) g₁
              (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) g₂ z.1)
          rw [diagTensorMap_mul]; rfl
      smul_zero := fun g => map_zero (actHom g)
      smul_add := fun g a b => map_add (actHom g) a b }

/-- Transport a `DistribMulAction Λ` across an `AddEquiv`. -/
private abbrev transportDistribMulAction {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (actB : DistribMulAction Λ B) : DistribMulAction Λ A where
  smul g a := e.symm (actB.smul g (e a))
  one_smul a := by
    let _ : DistribMulAction Λ B := actB
    change e.symm ((1 : Λ) • e a) = a
    rw [one_smul, e.symm_apply_apply]
  mul_smul g₁ g₂ a := by
    let _ : DistribMulAction Λ B := actB
    change e.symm ((g₁ * g₂) • e a) = e.symm (g₁ • e (e.symm (g₂ • e a)))
    rw [e.apply_symm_apply, mul_smul]
  smul_zero g := by
    let _ : DistribMulAction Λ B := actB
    change e.symm (g • e 0) = 0
    rw [map_zero, smul_zero, map_zero]
  smul_add g a₁ a₂ := by
    let _ : DistribMulAction Λ B := actB
    change e.symm (g • e (a₁ + a₂)) = e.symm (g • e a₁) + e.symm (g • e a₂)
    rw [map_add, smul_add, map_add]

end DiagonalAction

/-! ### Section 6: Change-of-Rings Module Structure and Paradox Resolution -/

section ChangeOfRings

variable {S : Type} [Ring S] {Λ : Type} [Group Λ] [MulSemiringAction Λ S]
variable {N : Type} [AddCommGroup N] [Module (SkewMonoidAlgebra S Λ)ᵐᵒᵖ N]
variable {Q : Type} [AddCommGroup Q] [Module (SkewMonoidAlgebra S Λ) Q]

private lemma op_smul_skew_eq_mul (s : S) (a : SkewMonoidAlgebra S Λ) :
    @HSMul.hSMul Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) (SkewMonoidAlgebra S Λ)
      (@instHSMul Sᵐᵒᵖ (SkewMonoidAlgebra S Λ)
        (Module.compHom (SkewMonoidAlgebra S Λ)
          (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op).toSMul)
      (op s) a = a * SkewMonoidAlgebra.single (1 : Λ) s :=
  op_smul_eq_mul (SkewMonoidAlgebra.single (1 : Λ) s) a

private noncomputable def inducedMulL (a : SkewMonoidAlgebra S Λ) :
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    BalancedTensor S (SkewMonoidAlgebra S Λ) Q →+
      BalancedTensor S (SkewMonoidAlgebra S Λ) Q :=
  letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  balancedLift (fun b m => tmul S (SkewMonoidAlgebra S Λ) Q (a * b) m)
    (fun b₁ b₂ m => by rw [mul_add, tmul_add_left])
    (fun b m₁ m₂ => tmul_add_right (a * b) m₁ m₂)
    (fun s b m => by
      rw [op_smul_skew_eq_mul s b, ← mul_assoc, ← op_smul_skew_eq_mul s (a * b)]
      exact tmul_smul s (a * b) m)

private noncomputable def inducedSmashHom :
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    SkewMonoidAlgebra S Λ →+* Module.End ℤ (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
  letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  { toFun := fun a =>
      { toFun := inducedMulL (S := S) (Λ := Λ) (Q := Q) a
        map_add' := (inducedMulL (S := S) (Λ := Λ) (Q := Q) a).map_add'
        map_smul' := fun n z => (inducedMulL (S := S) (Λ := Λ) (Q := Q) a).map_zsmul n z }
    map_one' := by
      ext z
      change inducedMulL (S := S) (Λ := Λ) (Q := Q) 1 z = z
      have h : inducedMulL (S := S) (Λ := Λ) (Q := Q) 1 = AddMonoidHom.id _ := by
        apply balanced_hom_ext; intro b m; simp [inducedMulL, balancedLift_tmul]
      exact DFunLike.congr_fun h z
    map_mul' := fun a₁ a₂ => by
      ext z
      change inducedMulL (S := S) (Λ := Λ) (Q := Q) (a₁ * a₂) z =
        inducedMulL (S := S) (Λ := Λ) (Q := Q) a₁ (inducedMulL (S := S) (Λ := Λ) (Q := Q) a₂ z)
      have h : inducedMulL (S := S) (Λ := Λ) (Q := Q) (a₁ * a₂) =
          (inducedMulL (S := S) (Λ := Λ) (Q := Q) a₁).comp
            (inducedMulL (S := S) (Λ := Λ) (Q := Q) a₂) := by
        apply balanced_hom_ext; intro b m; simp [inducedMulL, balancedLift_tmul, mul_assoc]
      exact DFunLike.congr_fun h z
    map_zero' := by
      ext z
      change inducedMulL (S := S) (Λ := Λ) (Q := Q) 0 z = 0
      have h : inducedMulL (S := S) (Λ := Λ) (Q := Q) 0 = 0 := by
        apply balanced_hom_ext; intro b m; simp [inducedMulL, balancedLift_tmul, tmul_zero_left]
      exact DFunLike.congr_fun h z
    map_add' := fun a₁ a₂ => by
      ext z
      change inducedMulL (S := S) (Λ := Λ) (Q := Q) (a₁ + a₂) z =
        inducedMulL (S := S) (Λ := Λ) (Q := Q) a₁ z + inducedMulL (S := S) (Λ := Λ) (Q := Q) a₂ z
      have h : inducedMulL (S := S) (Λ := Λ) (Q := Q) (a₁ + a₂) =
          inducedMulL (S := S) (Λ := Λ) (Q := Q) a₁ + inducedMulL (S := S) (Λ := Λ) (Q := Q) a₂ := by
        apply balanced_hom_ext; intro b m
        simp [inducedMulL, balancedLift_tmul, add_mul, tmul_add_left]
      exact DFunLike.congr_fun h z }

private noncomputable abbrev inducedSmashModule :
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
  letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  Module.compHom (BalancedTensor S (SkewMonoidAlgebra S Λ) Q)
    (inducedSmashHom (S := S) (Λ := Λ) (Q := Q))

private lemma inducedSmashModule_smul (a b : SkewMonoidAlgebra S Λ) (m : Q) :
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (inducedSmashModule (S := S) (Λ := Λ) (Q := Q)).toSMul)
      a (tmul S (SkewMonoidAlgebra S Λ) Q b m) = tmul S (SkewMonoidAlgebra S Λ) Q (a * b) m := by
  let _ : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  change inducedMulL (S := S) (Λ := Λ) (Q := Q) a (tmul S (SkewMonoidAlgebra S Λ) Q b m) = _
  dsimp only [inducedMulL]
  exact balancedLift_tmul (S := S) (N := SkewMonoidAlgebra S Λ) (M := Q)
    (A := BalancedTensor S (SkewMonoidAlgebra S Λ) Q) _ _ _ _ b m

private noncomputable def changeOfRingsEquiv :
    letI : Module Sᵐᵒᵖ N :=
      Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    letI : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
      inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
    BalancedTensor (SkewMonoidAlgebra S Λ) N (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) ≃+
      BalancedTensor S N Q := by
  letI : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  letI : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
    inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
  let step : N → BalancedTensor S (SkewMonoidAlgebra S Λ) Q →+ BalancedTensor S N Q := fun x =>
    balancedLift (fun a m => tmul S N Q (op a • x) m)
      (fun a₁ a₂ m => by rw [op_add, add_smul, tmul_add_left])
      (fun a m₁ m₂ => tmul_add_right (op a • x) m₁ m₂)
      (fun s a m => by
        rw [op_smul_skew_eq_mul s a, op_mul, mul_smul]
        exact tmul_smul s (op a • x) m)
  let toFun : BalancedTensor (SkewMonoidAlgebra S Λ) N
      (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) →+ BalancedTensor S N Q :=
    balancedLift (fun x t => step x t)
      (fun x₁ x₂ t => by
        have h : step (x₁ + x₂) = step x₁ + step x₂ := by
          apply balanced_hom_ext; intro a m
          simp [step, balancedLift_tmul, smul_add, tmul_add_left]
        exact DFunLike.congr_fun h t)
      (fun x t₁ t₂ => map_add (step x) t₁ t₂)
      (fun c x t => by
        have h : step (op c • x) = (step x).comp
            { toFun := fun u => c • u, map_zero' := smul_zero c, map_add' := smul_add c } := by
          apply balanced_hom_ext; intro a m
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            inducedSmashModule_smul, step, balancedLift_tmul]
          rw [smul_smul, ← op_mul]
        exact DFunLike.congr_fun h t)
  let invFun : BalancedTensor S N Q →+
      BalancedTensor (SkewMonoidAlgebra S Λ) N (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
    balancedLift
      (fun x m => tmul (SkewMonoidAlgebra S Λ) N _ x
        (tmul S (SkewMonoidAlgebra S Λ) Q (1 : SkewMonoidAlgebra S Λ) m))
      (fun x₁ x₂ m => tmul_add_left x₁ x₂ _)
      (fun x m₁ m₂ => by rw [tmul_add_right, tmul_add_right])
      (fun s x m => by
        have h1 : tmul S (SkewMonoidAlgebra S Λ) Q (1 : SkewMonoidAlgebra S Λ) (s • m) =
            SkewMonoidAlgebra.single (1 : Λ) s •
              tmul S (SkewMonoidAlgebra S Λ) Q (1 : SkewMonoidAlgebra S Λ) m := by
          rw [← tmul_smul, inducedSmashModule_smul]
          congr 1
          change (1 : SkewMonoidAlgebra S Λ) * SkewMonoidAlgebra.single (1 : Λ) s =
            SkewMonoidAlgebra.single (1 : Λ) s * 1
          rw [one_mul, mul_one]
        rw [h1, ← tmul_smul]
        rfl)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        have h : invFun.comp toFun = AddMonoidHom.id _ := by
          apply balanced_hom_ext; intro x t
          let f₁ : BalancedTensor S (SkewMonoidAlgebra S Λ) Q →+
              BalancedTensor (SkewMonoidAlgebra S Λ) N
                (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
            (invFun.comp toFun).comp
              { toFun := fun u => tmul (SkewMonoidAlgebra S Λ) N _ x u
                map_zero' := tmul_zero_right x
                map_add' := fun u₁ u₂ => tmul_add_right x u₁ u₂ }
          let f₂ : BalancedTensor S (SkewMonoidAlgebra S Λ) Q →+
              BalancedTensor (SkewMonoidAlgebra S Λ) N
                (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
            { toFun := fun u => tmul (SkewMonoidAlgebra S Λ) N _ x u
              map_zero' := tmul_zero_right x
              map_add' := fun u₁ u₂ => tmul_add_right x u₁ u₂ }
          have heq : f₁ = f₂ := by
            apply balanced_hom_ext; intro a m
            change invFun (toFun (tmul (SkewMonoidAlgebra S Λ) N _ x
              (tmul S (SkewMonoidAlgebra S Λ) Q a m))) =
              tmul (SkewMonoidAlgebra S Λ) N _ x (tmul S (SkewMonoidAlgebra S Λ) Q a m)
            simp only [toFun, step, invFun, balancedLift_tmul]
            rw [tmul_smul, inducedSmashModule_smul, mul_one]
          exact DFunLike.congr_fun heq t
        exact DFunLike.congr_fun h z
      right_inv := fun z => by
        have h : toFun.comp invFun = AddMonoidHom.id _ := by
          apply balanced_hom_ext; intro x m
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, invFun, toFun, step,
            balancedLift_tmul, op_one, one_smul]
        exact DFunLike.congr_fun h z
      map_add' := map_add toFun }

private lemma changeOfRingsEquiv_tmul (x : N) (a : SkewMonoidAlgebra S Λ) (m : Q) :
    letI : Module Sᵐᵒᵖ N :=
      Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    letI : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
      inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
    changeOfRingsEquiv (S := S) (Λ := Λ) (N := N) (Q := Q)
      (tmul (SkewMonoidAlgebra S Λ) N _ x (tmul S (SkewMonoidAlgebra S Λ) Q a m)) =
      tmul S N Q (op a • x) m := by
  let _ : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  let _ : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
    inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
  dsimp only [changeOfRingsEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [balancedLift_tmul, balancedLift_tmul]

private noncomputable def rightLambdaMap (g : Λ) :
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    letI : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
      inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
    BalancedTensor S (SkewMonoidAlgebra S Λ) Q →ₗ[SkewMonoidAlgebra S Λ]
      BalancedTensor S (SkewMonoidAlgebra S Λ) Q := by
  letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  letI : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  letI : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
    inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
  let fn : BalancedTensor S (SkewMonoidAlgebra S Λ) Q →+
      BalancedTensor S (SkewMonoidAlgebra S Λ) Q :=
    balancedLift
      (fun a m => tmul S (SkewMonoidAlgebra S Λ) Q
        (a * SkewMonoidAlgebra.single g⁻¹ (1 : S)) (SkewMonoidAlgebra.single g (1 : S) • m))
      (fun a₁ a₂ m => by rw [add_mul, tmul_add_left])
      (fun a m₁ m₂ => by rw [smul_add, tmul_add_right])
      (fun s a m => by
        rw [op_smul_skew_eq_mul s a, mul_assoc, single_one_mul_single_inv, ← mul_assoc,
          ← op_smul_skew_eq_mul (g • s) (a * SkewMonoidAlgebra.single g⁻¹ (1 : S))]
        have hR : SkewMonoidAlgebra.single g (1 : S) • (s • m) =
            (g • s) • (SkewMonoidAlgebra.single g (1 : S) • m) := by
          change SkewMonoidAlgebra.single g (1 : S) • (SkewMonoidAlgebra.single (1 : Λ) s • m) =
            SkewMonoidAlgebra.single (1 : Λ) (g • s) • (SkewMonoidAlgebra.single g (1 : S) • m)
          rw [smul_smul, smul_smul, single_mul_single_one]
        exact (tmul_smul (g • s) (a * SkewMonoidAlgebra.single g⁻¹ (1 : S))
          (SkewMonoidAlgebra.single g (1 : S) • m)).trans
            (congr_arg (tmul S (SkewMonoidAlgebra S Λ) Q _) hR.symm))
  refine
    { toFun := fn
      map_add' := fn.map_add'
      map_smul' := fun c u => by
        have h : fn.comp { toFun := fun t => c • t, map_zero' := smul_zero c, map_add' := smul_add c } =
            AddMonoidHom.comp
              { toFun := fun t => c • t, map_zero' := smul_zero c, map_add' := smul_add c } fn := by
          apply balanced_hom_ext; intro a m
          simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            inducedSmashModule_smul, fn, balancedLift_tmul, mul_assoc]
        exact DFunLike.congr_fun h u }

private lemma rightLambdaMap_tmul (g : Λ) (a : SkewMonoidAlgebra S Λ) (m : Q) :
    letI : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    letI : Module S Q :=
      Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    letI : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
      inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
    rightLambdaMap (S := S) (Λ := Λ) (Q := Q) g
      (tmul S (SkewMonoidAlgebra S Λ) Q a m) =
      tmul S (SkewMonoidAlgebra S Λ) Q
        (a * SkewMonoidAlgebra.single g⁻¹ (1 : S))
        (SkewMonoidAlgebra.single g (1 : S) • m) := by
  let _ : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
    Module.compHom (SkewMonoidAlgebra S Λ)
      (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let _ : Module S Q :=
    Module.compHom Q (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
  let _ : Module (SkewMonoidAlgebra S Λ) (BalancedTensor S (SkewMonoidAlgebra S Λ) Q) :=
    inducedSmashModule (S := S) (Λ := Λ) (Q := Q)
  dsimp only [rightLambdaMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact balancedLift_tmul (S := S) (N := SkewMonoidAlgebra S Λ) (M := Q)
    (A := BalancedTensor S (SkewMonoidAlgebra S Λ) Q) _ _ _ _ a m

end ChangeOfRings

end OMA.P_mo_281428

/-! ### Section 7: Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_281428.main := by
  open MulOpposite OMA.S_mo_281428 OMA.P_mo_281428 in
  intro S _ I Λ _ _ hI N _ _
  let _ : Module Sᵐᵒᵖ N :=
    Module.compHom N (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
  let instQ : Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient := quotientSmashModule I hI
  refine ⟨instQ, fun g s x => quotientSmashModule_single I hI g s x, ?_, ?_, ?_⟩
  · -- Part 1: Existence of a projective SΛ-resolution whose terms are S-projective
    let _ : Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient := instQ
    exact ⟨freeLeftRes (SkewMonoidAlgebra S Λ) I.ringCon.Quotient,
      fun n => projective_restrict_S ((freeLeftRes (SkewMonoidAlgebra S Λ) I.ringCon.Quotient).obj n)⟩
  · -- Part 2: Canonical Λ-module structure on Tor^S_n(N, S/I) for every projective S-resolution L
    let _ : Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient := instQ
    let _ : Module S I.ringCon.Quotient :=
      Module.compHom I.ringCon.Quotient (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    intro L dN hdN εN hεN
    let P₀ := freeLeftRes (SkewMonoidAlgebra S Λ) I.ringCon.Quotient
    have hproj₀ : ∀ n, @Module.Projective S _ (P₀.obj n) _
        (Module.compHom (P₀.obj n) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))) :=
      fun n => projective_restrict_S (P₀.obj n)
    let LP₀ := restrictRes S Λ I.ringCon.Quotient P₀ hproj₀
    let dNP₀ : ∀ n, BalancedTensor S N (LP₀.obj (n + 1)) →+ BalancedTensor S N (LP₀.obj n) :=
      fun n => tensorMapRight (S := S) (N := N) (LP₀.d n)
    have hdNP₀ : ∀ n x y, dNP₀ n (tmul S N (LP₀.obj (n + 1)) x y) =
        tmul S N (LP₀.obj n) x (LP₀.d n y) :=
      fun n x y => tensorMapRight_tmul (LP₀.d n) x y
    let εNP₀ : BalancedTensor S N (LP₀.obj 0) →+ BalancedTensor S N I.ringCon.Quotient :=
      tensorMapRight (S := S) (N := N) LP₀.ε
    have hεNP₀ : ∀ x y, εNP₀ (tmul S N (LP₀.obj 0) x y) =
        tmul S N I.ringCon.Quotient x (LP₀.ε y) :=
      fun x y => tensorMapRight_tmul LP₀.ε x y
    let act₀ := chainAct (S := S) (Λ := Λ) (N := N) P₀ hproj₀ dNP₀ hdNP₀
    let eTo₀ : ∀ n, TorGroup S N I.ringCon.Quotient L dN n ≃+
        TorGroup S N I.ringCon.Quotient LP₀ dNP₀ n :=
      fun n => torEquiv dN hdN dNP₀ hdNP₀ n
    let act : ∀ n, DistribMulAction Λ (TorGroup S N I.ringCon.Quotient L dN n) :=
      fun n => transportDistribMulAction (eTo₀ n) (act₀ n)
    refine ⟨act, ?_, ?_⟩
    · -- Part 2(a): Degree-0 explicit formula
      let e0 := torZeroEquiv L dN hdN εN hεN
      let e0₀ := torZeroEquiv LP₀ dNP₀ hdNP₀ εNP₀ hεNP₀
      have he0_comm : ∀ c, e0₀ (eTo₀ 0 c) = e0 c := by
        obtain ⟨φ, hφ⟩ := exists_chainLift L LP₀
        intro c
        rw [torEquiv_eq_torMap dN hdN dNP₀ hdNP₀ φ hφ 0 c]
        induction c using QuotientAddGroup.induction_on with
        | H z =>
          rcases z with ⟨z, _⟩
          change e0₀ (torMap dN hdN dNP₀ hdNP₀ φ hφ 0 (QuotientAddGroup.mk ⟨z, trivial⟩)) = εN z
          rw [torMap_mk dN hdN dNP₀ hdNP₀ φ hφ 0 ⟨z, trivial⟩
            ⟨tensorMapRight (S := S) (N := N) (φ 0) z, trivial⟩ rfl]
          change εNP₀ (tensorMapRight (S := S) (N := N) (φ 0) z) = εN z
          rw [εN_eq_tensorMapRight L εN hεN, ← AddMonoidHom.comp_apply]
          dsimp only [εNP₀]
          rw [← tensorMapRight_comp]
          have hεeq : LP₀.ε.comp (φ 0) = L.ε := LinearMap.ext hφ.comm_ε
          rw [hεeq]
      refine ⟨e0, fun _ => rfl, ?_⟩
      intro g x s
      let t := tmul S N I.ringCon.Quotient x (I.ringCon.mk' s)
      obtain ⟨p, hp⟩ := P₀.ε_surj (I.ringCon.mk' s)
      have hpre : e0₀ (QuotientAddGroup.mk ⟨tmul S N (LP₀.obj 0) x p, trivial⟩) = t := by
        change εNP₀ (tmul S N (LP₀.obj 0) x p) = t
        rw [hεNP₀ x p]
        exact congr_arg (tmul S N I.ringCon.Quotient x) hp
      have hsymm : eTo₀ 0 (e0.symm t) = QuotientAddGroup.mk ⟨tmul S N (LP₀.obj 0) x p, trivial⟩ := by
        apply e0₀.injective
        rw [he0_comm, e0.apply_symm_apply, hpre]
      change e0 ((eTo₀ 0).symm ((act₀ 0).smul g (eTo₀ 0 (e0.symm t)))) = _
      rw [← he0_comm, (eTo₀ 0).apply_symm_apply, hsymm]
      let _ : Module S (P₀.obj 0) :=
        Module.compHom (P₀.obj 0) (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
      change εNP₀ (diagTensorMap (S := S) (Λ := Λ) (N := N) (P₀.obj 0) g
        (tmul S N (P₀.obj 0) x p)) = _
      rw [diagTensorMap_tmul (P₀.obj 0) g x p]
      exact (hεNP₀ (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
        (SkewMonoidAlgebra.single g (1 : S) • p)).trans (by
          change tmul S N I.ringCon.Quotient (op (SkewMonoidAlgebra.single g⁻¹ (1 : S)) • x)
            (P₀.ε (SkewMonoidAlgebra.single g (1 : S) • p)) = _
          rw [map_smul, hp, quotientSmashModule_single I hI g 1 s, one_mul])
    · -- Part 2(b): Λ-equivariant comparison with EVERY projective SΛ-resolution P
      intro P hproj dNP hdNP φ hφ actP hactP n
      let LP := restrictRes S Λ I.ringCon.Quotient P hproj
      let eP := torEquiv dN hdN dNP hdNP n
      refine ⟨eP, ?_, ?_⟩
      · intro z w φN hφN hzw
        rw [torEquiv_eq_torMap dN hdN dNP hdNP φ hφ n]
        have hφN_eq : φN = tensorMapRight (S := S) (N := N) (φ n) := by
          apply balanced_hom_ext; intro x y; rw [hφN, tensorMapRight_tmul]
        rw [hφN_eq] at hzw
        exact torMap_mk dN hdN dNP hdNP φ hφ n z w hzw
      · intro g c
        obtain ⟨ψ, hψ⟩ := exists_chainLift P₀ P
        let ψS : ∀ k, LP₀.obj k →ₗ[S] LP.obj k := fun k =>
          { toFun := ψ k
            map_add' := (ψ k).map_add'
            map_smul' := fun s x => (ψ k).map_smul' (SkewMonoidAlgebra.singleOneRingHom s) x }
        have hψS : IsChainLift S I.ringCon.Quotient LP₀ LP ψS :=
          ⟨hψ.comm_d, hψ.comm_ε⟩
        let e₀P := torEquiv dNP₀ hdNP₀ dNP hdNP n
        have hfactor : ∀ u, eP u = e₀P (eTo₀ n u) := by
          intro u
          obtain ⟨α, hα⟩ := exists_chainLift L LP₀
          rw [torEquiv_eq_torMap dN hdN dNP₀ hdNP₀ α hα n u,
            torEquiv_eq_torMap dNP₀ hdNP₀ dNP hdNP ψS hψS n,
            ← AddMonoidHom.comp_apply,
            ← torMap_comp (S := S) (N := N) dN hdN dNP₀ hdNP₀ dNP hdNP α hα ψS hψS n,
            torEquiv_eq_torMap dN hdN dNP hdNP (fun k => (ψS k).comp (α k))
              ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hα.comm_d, hψS.comm_d],
               fun x => by rw [LinearMap.comp_apply, hψS.comm_ε, hα.comm_ε]⟩ n u]
        rw [hfactor ((act n).smul g c), hfactor c]
        change e₀P (eTo₀ n ((eTo₀ n).symm ((act₀ n).smul g (eTo₀ n c)))) = (actP n).smul g (e₀P (eTo₀ n c))
        rw [(eTo₀ n).apply_symm_apply]
        generalize eTo₀ n c = y
        rw [torEquiv_eq_torMap dNP₀ hdNP₀ dNP hdNP ψS hψS n,
          torEquiv_eq_torMap dNP₀ hdNP₀ dNP hdNP ψS hψS n]
        induction y using QuotientAddGroup.induction_on with
        | H z =>
          have hcomm_d₀ : ∀ k, (diagTensorMap (S := S) (Λ := Λ) (N := N) (P₀.obj k) g).comp (dNP₀ k) =
              (dNP₀ k).comp (diagTensorMap (S := S) (Λ := Λ) (N := N) (P₀.obj (k + 1)) g) := by
            intro k; rw [dN_eq_tensorMapRight LP₀ dNP₀ hdNP₀ k]
            exact diagTensorMap_comm_linear (S := S) (Λ := Λ) (N := N) (P₀.d k) g
          have hcomm_ψ : ∀ k, (tensorMapRight (S := S) (N := N) (ψS k)).comp (dNP₀ k) =
              (dNP k).comp (tensorMapRight (S := S) (N := N) (ψS (k + 1))) := by
            intro k
            rw [dN_eq_tensorMapRight LP₀ dNP₀ hdNP₀ k, dN_eq_tensorMapRight LP dNP hdNP k,
              ← tensorMapRight_comp, ← tensorMapRight_comp]
            congr 1; ext x; exact hψS.comm_d k x
          have hcomm_dP : ∀ k, (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj k) g).comp (dNP k) =
              (dNP k).comp (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj (k + 1)) g) := by
            intro k; rw [dN_eq_tensorMapRight LP dNP hdNP k]
            exact diagTensorMap_comm_linear (S := S) (Λ := Λ) (N := N) (P.d k) g
          let gz : TensorCycles S N I.ringCon.Quotient LP₀ dNP₀ n :=
            ⟨diagTensorMap (S := S) (Λ := Λ) (N := N) (P₀.obj n) g z.1, by
              cases n with
              | zero => trivial
              | succ k =>
                change dNP₀ k (diagTensorMap (S := S) (Λ := Λ) (N := N) (P₀.obj (k + 1)) g z.1) = 0
                have hc := DFunLike.congr_fun (hcomm_d₀ k) z.1
                have hz : dNP₀ k z.1 = 0 := z.2
                exact hc.symm.trans
                  ((congr_arg (diagTensorMap (S := S) (Λ := Λ) (N := N) (P₀.obj k) g) hz).trans
                    (map_zero _))⟩
          let ψz : TensorCycles S N I.ringCon.Quotient LP dNP n :=
            ⟨tensorMapRight (S := S) (N := N) (ψS n) z.1, by
              cases n with
              | zero => trivial
              | succ k =>
                change dNP k (tensorMapRight (S := S) (N := N) (ψS (k + 1)) z.1) = 0
                have hc := DFunLike.congr_fun (hcomm_ψ k) z.1
                have hz : dNP₀ k z.1 = 0 := z.2
                simp only [AddMonoidHom.comp_apply, hz, map_zero] at hc
                exact hc.symm⟩
          let gψz : TensorCycles S N I.ringCon.Quotient LP dNP n :=
            ⟨diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) g ψz.1, by
              cases n with
              | zero => trivial
              | succ k =>
                change dNP k (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj (k + 1)) g ψz.1) = 0
                have hc := DFunLike.congr_fun (hcomm_dP k) ψz.1
                have hz : dNP k ψz.1 = 0 := ψz.2
                exact hc.symm.trans
                  ((congr_arg (diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj k) g) hz).trans
                    (map_zero _))⟩
          have hdiag_comm : tensorMapRight (S := S) (N := N) (ψS n) gz.1 = gψz.1 :=
            (DFunLike.congr_fun
              (diagTensorMap_comm_linear (S := S) (Λ := Λ) (N := N) (ψ n) g) z.1).symm
          have hLHS : torMap dNP₀ hdNP₀ dNP hdNP ψS hψS n ((act₀ n).smul g (QuotientAddGroup.mk z)) =
              QuotientAddGroup.mk gψz := by
            change torMap dNP₀ hdNP₀ dNP hdNP ψS hψS n (QuotientAddGroup.mk gz) = QuotientAddGroup.mk gψz
            exact torMap_mk dNP₀ hdNP₀ dNP hdNP ψS hψS n gz gψz hdiag_comm
          have hRHS : (actP n).smul g (torMap dNP₀ hdNP₀ dNP hdNP ψS hψS n (QuotientAddGroup.mk z)) =
              QuotientAddGroup.mk gψz := by
            rw [torMap_mk dNP₀ hdNP₀ dNP hdNP ψS hψS n z ψz rfl]
            exact hactP n g ψz gψz ⟨diagTensorMap (S := S) (Λ := Λ) (N := N) (P.obj n) g,
              fun x p => diagTensorMap_tmul (P.obj n) g x p, rfl⟩
          rw [hLHS, hRHS]
  · -- Part 3: Change-of-rings paradox resolution
    let _ : Module (SkewMonoidAlgebra S Λ) I.ringCon.Quotient := instQ
    let _ : Module S I.ringCon.Quotient :=
      Module.compHom I.ringCon.Quotient (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ))
    let _ : Module Sᵐᵒᵖ (SkewMonoidAlgebra S Λ) :=
      Module.compHom (SkewMonoidAlgebra S Λ)
        (SkewMonoidAlgebra.singleOneRingHom (k := S) (G := Λ)).op
    let instInd := inducedSmashModule (S := S) (Λ := Λ) (Q := I.ringCon.Quotient)
    refine ⟨instInd, fun a b m => inducedSmashModule_smul a b m, ?_⟩
    let _ : Module (SkewMonoidAlgebra S Λ)
      (BalancedTensor S (SkewMonoidAlgebra S Λ) I.ringCon.Quotient) := instInd
    let Φ := changeOfRingsEquiv (S := S) (Λ := Λ) (N := N) (Q := I.ringCon.Quotient)
    refine ⟨Φ, ?_, ?_, ?_⟩
    · intro x a m
      exact changeOfRingsEquiv_tmul x a m
    · intro g x a m
      rw [← inducedSmashModule_smul (SkewMonoidAlgebra.single g (1 : S)) a m,
        ← tmul_smul, smul_smul, ← op_mul, single_inv_mul_single, op_one, one_smul]
    · intro g
      let rg := rightLambdaMap (S := S) (Λ := Λ) (Q := I.ringCon.Quotient) g
      refine ⟨rg, fun a m => rightLambdaMap_tmul g a m, ?_⟩
      intro x a m
      rw [rightLambdaMap_tmul g a m, changeOfRingsEquiv_tmul, op_mul, mul_smul]
