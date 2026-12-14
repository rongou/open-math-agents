import OMAStatements.S_mo_423714
import Mathlib
-- Credit: @pankajarm

open TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_423714

noncomputable section

theorem end_lie {M : Type} [AddCommGroup M] [Module ℂ M] (f g : Module.End ℂ M) :
    ⁅f, g⁆ = f * g - g * f := rfl

section PartA

variable {A W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

theorem fiber_tmul (e : A →ₐ[ℂ] ℂ) (a : A) (w : W) :
    fiber (W := W) e (a ⊗ₜ w) = e a • w := by
  simp [fiber]

theorem fiber_smul (e : A →ₐ[ℂ] ℂ) (a : A) (v : Bundle A W) :
    fiber e (a • v) = e a • fiber e v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a' w =>
    rw [TensorProduct.smul_tmul', fiber_tmul, fiber_tmul, smul_eq_mul, map_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem diagonal_tmul (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (x : L) (a : A) (w : W) :
    diagonal d s x (a ⊗ₜ w) = d x a ⊗ₜ w + a ⊗ₜ s x w := by
  simp [diagonal]

theorem diagonal_leibniz (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (x : L) (a : A) (v : Bundle A W) :
    diagonal d s x (a • v) = d x a • v + a • diagonal d s x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a' w =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, diagonal_tmul, diagonal_tmul, Derivation.leibniz,
      smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, smul_eq_mul, add_tmul, mul_comm a' (d x a)]
    abel
  | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add, smul_add]; abel

theorem diagonal_lie (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (x y : L) : diagonal d s ⁅x, y⁆ = ⁅diagonal d s x, diagonal d s y⁆ := by
  apply TensorProduct.ext'
  intro a w
  rw [end_lie, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    diagonal_tmul, diagonal_tmul, diagonal_tmul, map_add, map_add, diagonal_tmul,
    diagonal_tmul, diagonal_tmul, diagonal_tmul, LieHom.map_lie, LieHom.map_lie,
    Derivation.commutator_apply, end_lie, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, sub_tmul, tmul_sub]
  abel

theorem fiber_diagonal (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (hd : ∀ x a, e (d x a) = 0) (x : L) (v : Bundle A W) :
    fiber e (diagonal d s x v) = s x (fiber e v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [diagonal_tmul, map_add, fiber_tmul, fiber_tmul, fiber_tmul, hd, zero_smul, zero_add,
      map_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

theorem presents_fiber (e : A →ₐ[ℂ] ℂ) : PresentsFiber e (fiber (W := W) e) := by
  refine ⟨?_, fiber_smul e, ?_⟩
  · intro w
    exact ⟨1 ⊗ₜ w, by rw [fiber_tmul, map_one, one_smul]⟩
  · intro m
    constructor
    · intro hm
      have key : ∀ v : Bundle A W, v - (1 : A) ⊗ₜ fiber e v ∈
          RingHom.ker e.toRingHom • (⊤ : Submodule A (Bundle A W)) := by
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul a w =>
          rw [fiber_tmul, ← TensorProduct.smul_tmul, ← sub_tmul]
          have h1 : (a - e a • (1 : A)) ⊗ₜ[ℂ] w = (a - e a • (1 : A)) • ((1 : A) ⊗ₜ[ℂ] w) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1]
          apply Submodule.smul_mem_smul _ Submodule.mem_top
          rw [RingHom.mem_ker]
          simp [Algebra.smul_def]
        | add y z hy hz =>
          have := Submodule.add_mem _ hy hz
          rw [map_add, tmul_add]
          convert this using 1
          abel
      have := key m
      rwa [hm, tmul_zero, sub_zero] at this
    · intro hm
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro a ha n _
        rw [fiber_smul]
        have ha' : e a = 0 := ha
        rw [ha', zero_smul]
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]


theorem forget_apply (f : Module.End A (Bundle A W)) (v : Bundle A W) : forget f v = f v := rfl

theorem twisted_apply (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : L →ₗ[ℂ] Module.End A (Bundle A W)) (x : L) (v : Bundle A W) :
    twisted d s b x v = diagonal d s x v + b x v := rfl

/-- The Lie homomorphism attached to a cocycle. -/
def twistedHom {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : Cocycles e d s) : L →ₗ⁅ℂ⁆ Module.End ℂ (Bundle A W) where
  toFun x := twisted d s b.oneForm x
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    simp only [twisted_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    simp only [twisted_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add]
  map_lie' := by
    intro x y
    have hf := b.flat x y
    have e1 : twisted d s b.oneForm ⁅x, y⁆ = diagonal d s ⁅x, y⁆ + forget (b.oneForm ⁅x, y⁆) := rfl
    have e2 : ∀ z, twisted d s b.oneForm z = diagonal d s z + forget (b.oneForm z) :=
      fun _ => rfl
    rw [e1, e2 x, e2 y, hf, diagonal_lie]
    simp only [end_lie]
    noncomm_ring

/-- Action attached to a cocycle. -/
def toAction {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hd : ∀ x a, e (d x a) = 0) (b : Cocycles e d s) : Action e d s where
  rep := twistedHom d s b
  leibniz x a v := by
    show diagonal d s x (a • v) + b.oneForm x (a • v) =
      d x a • v + a • (diagonal d s x v + b.oneForm x v)
    rw [diagonal_leibniz, map_smul, smul_add, add_assoc]
  reduction x v := by
    change fiber e (twisted d s b.oneForm x v) = _
    rw [twisted_apply, map_add, b.vanishes, add_zero, fiber_diagonal e d s hd]

/-- One-form attached to an action. -/
def ofActionForm {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A} {s : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    (p : Action e d s) : L →ₗ[ℂ] Module.End A (Bundle A W) where
  toFun x :=
    { toFun := fun v => p.rep x v - diagonal d s x v
      map_add' := fun v w => by rw [map_add, map_add]; abel
      map_smul' := fun a v => by
        rw [p.leibniz, diagonal_leibniz, RingHom.id_apply, smul_sub]
        abel }
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    show p.rep (x + y) v - diagonal d s (x + y) v =
      (p.rep x v - diagonal d s x v) + (p.rep y v - diagonal d s y v)
    simp only [map_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    show p.rep (c • x) v - diagonal d s (c • x) v = c • (p.rep x v - diagonal d s x v)
    simp only [map_smul, LinearMap.smul_apply, smul_sub]

theorem ofActionForm_apply {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (p : Action e d s) (x : L) (v : Bundle A W) :
    ofActionForm p x v = p.rep x v - diagonal d s x v := rfl

theorem forget_ofActionForm {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (p : Action e d s) (x : L) :
    forget (ofActionForm p x) = p.rep x - diagonal d s x := by
  exact LinearMap.ext fun v => rfl

/-- Cocycle attached to an action. -/
def ofAction {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hd : ∀ x a, e (d x a) = 0) (p : Action e d s) : Cocycles e d s where
  oneForm := ofActionForm p
  vanishes x v := by
    rw [ofActionForm_apply, map_sub, p.reduction, fiber_diagonal e d s hd, sub_self]
  flat x y := by
    refine LinearMap.ext fun v => ?_
    rw [forget_apply, ofActionForm_apply, LieHom.map_lie, diagonal_lie]
    simp only [end_lie, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      forget_apply, ofActionForm_apply, map_sub]
    abel

theorem twisted_ofAction {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (hd : ∀ x a, e (d x a) = 0) (p : Action e d s) (x : L)
    (v : Bundle A W) : twisted d s (ofAction d s hd p).oneForm x v = p.rep x v := by
  rw [twisted_apply]
  change diagonal d s x v + (p.rep x v - diagonal d s x v) = _
  abel

theorem cocycles_ext {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (b c : Cocycles e d s) (h : b.oneForm = c.oneForm) : b = c := by
  cases b; cases c; cases h; rfl

theorem action_ext {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (b c : Action e d s) (h : b.rep = c.rep) : b = c := by
  cases b; cases c; cases h; rfl

/-- The equivalence between cocycles and actions. -/
def cocycleEquiv {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hd : ∀ x a, e (d x a) = 0) : Cocycles e d s ≃ Action e d s where
  toFun := toAction d s hd
  invFun := ofAction d s hd
  left_inv b := by
    apply cocycles_ext
    refine LinearMap.ext fun x => LinearMap.ext fun v => ?_
    change (twisted d s b.oneForm x v) - diagonal d s x v = b.oneForm x v
    rw [twisted_apply]
    abel
  right_inv p := by
    apply action_ext
    refine LieHom.ext fun x => LinearMap.ext fun v => ?_
    exact twisted_ofAction d s hd p x v

omit [LieRing L] [LieAlgebra ℂ L] in
theorem colCrit_iff {M N ι : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]
    (B : Module.Basis ι ℂ M) (p : L → Module.End ℂ M) (q : L → Module.End ℂ N) :
    (∃ g : M ≃ₗ[ℂ] N, ∀ x v, g (p x v) = q x (g v)) ↔ ColumnCriterion B p q := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨B.map g, (B.map g).linearIndependent, (B.map g).span_eq, ?_⟩
    intro x i
    rw [Module.Basis.map_apply, ← hg]
    conv_lhs => rw [← B.linearCombination_repr (p x (B i)), Finsupp.linearCombination_apply,
      map_finsuppSum]
    simp only [map_smul, Module.Basis.map_apply]
  · rintro ⟨u, hli, hsp, hu⟩
    let C : Module.Basis ι ℂ N := Module.Basis.mk hli hsp.ge
    refine ⟨B.equiv C (Equiv.refl ι), ?_⟩
    intro x
    have key : ((B.equiv C (Equiv.refl ι)).toLinearMap ∘ₗ p x) =
        (q x ∘ₗ (B.equiv C (Equiv.refl ι)).toLinearMap) := by
      apply B.ext
      intro i
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Module.Basis.equiv_apply, Equiv.refl_apply, C, Module.Basis.mk_apply]
      rw [hu]
      conv_lhs => rw [← B.linearCombination_repr (p x (B i)), Finsupp.linearCombination_apply,
        map_finsuppSum]
      simp only [map_smul, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
    intro v
    exact LinearMap.congr_fun key v

theorem partA (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (hd : ∀ x a, e (d x a) = 0) :
    PresentsFiber e (fiber (W := W) e) ∧
      ∃ F : Cocycles e d s ≃ Action e d s,
        (∀ b x v, (F b).rep x v = twisted d s b.oneForm x v) ∧
        (∀ b c, Isomorphic (F b) (F c) ↔ Gauge b c) ∧
        (∀ {ι : Type} (B : Module.Basis ι ℂ (Bundle A W)) (b c : Cocycles e d s),
          (∃ g : Bundle A W ≃ₗ[ℂ] Bundle A W,
            ∀ x v, g ((F b).rep x v) = (F c).rep x (g v)) ↔
            ColumnCriterion B (twisted d s b.oneForm) (twisted d s c.oneForm)) := by
  refine ⟨presents_fiber e, cocycleEquiv d s hd, fun _ _ _ => rfl, ?_, ?_⟩
  · intro b c
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, fun x v => ?_⟩
      have h := hg x v
      change g (twisted d s b.oneForm x v) = twisted d s c.oneForm x (g v) at h
      rw [twisted_apply, twisted_apply, map_add] at h
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
    · rintro ⟨g, hg⟩
      refine ⟨g, fun x v => ?_⟩
      have h := hg x v
      change g (twisted d s b.oneForm x v) = twisted d s c.oneForm x (g v)
      rw [twisted_apply, twisted_apply, map_add]
      rw [sub_eq_sub_iff_add_eq_add] at h
      rw [add_comm, h, add_comm]
  · intro ι B b c
    exact colCrit_iff B (twisted d s b.oneForm) (twisted d s c.oneForm)

end PartA

section PartB

variable {A M W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

omit [Module ℂ M] [IsScalarTower ℂ A M] [Algebra ℂ A] in
theorem coord_mem {K : Type} (bM : Module.Basis K A M) (J : Ideal A) (v : M)
    (hv : v ∈ J • (⊤ : Submodule A M)) (k : K) : bM.repr v k ∈ J := by
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha n _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact J.mul_mem_right _ ha
  · intro x y hx hy
    rw [map_add, Finsupp.add_apply]
    exact J.add_mem hx hy

omit [IsScalarTower ℂ A M] in
theorem q_lc {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W)
    (hq : ∀ a m, q (a • m) = e a • q m) (bM : Module.Basis K A M) (c : K →₀ ℂ) :
    q (Finsupp.linearCombination A bM (c.mapRange (algebraMap ℂ A) (map_zero _))) =
      Finsupp.linearCombination ℂ (fun k => q (bM k)) c := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i => zero_smul A (bM i)), map_finsuppSum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [hq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- The fiber basis. -/
def fiberBasis {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) : Module.Basis K ℂ W :=
  Module.Basis.mk (v := fun k => q (bM k))
    (by
      rw [linearIndependent_iff]
      intro l hl
      rw [← q_lc e q hq.2.1 bM l] at hl
      have hm := (hq.2.2 _).mp hl
      ext k
      have hk := coord_mem bM _ _ hm k
      rw [Module.Basis.repr_linearCombination, Finsupp.mapRange_apply, RingHom.mem_ker] at hk
      have : e (algebraMap ℂ A (l k)) = l k := by
        rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finsupp.zero_apply, ← this]
      exact hk)
    (by
      intro w _
      obtain ⟨m, rfl⟩ := hq.1 w
      have hm : m ∈ Submodule.span A (Set.range bM) := by rw [bM.span_eq]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx
        rw [hq.2.1]
        exact Submodule.smul_mem _ _ hx)

omit [IsScalarTower ℂ A M] in
theorem fiberBasis_apply {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) (k : K) : fiberBasis e q hq bM k = q (bM k) := by
  simp [fiberBasis]

/-- The trivialization. -/
def triv {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) : M ≃ₗ[A] Bundle A W :=
  bM.equiv (Algebra.TensorProduct.basis A (fiberBasis e q hq bM)) (Equiv.refl K)

omit [IsScalarTower ℂ A M] in
theorem fiber_triv {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) (m : M) : fiber e (triv e q hq bM m) = q m := by
  have hm : m ∈ Submodule.span A (Set.range bM) := by rw [bM.span_eq]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨k, rfl⟩
    rw [triv, Module.Basis.equiv_apply, Equiv.refl_apply, Algebra.TensorProduct.basis_apply,
      fiber_tmul, map_one, one_smul, fiberBasis_apply]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, map_add]
  · intro a x _ hx
    rw [map_smul, fiber_smul, hx, hq.2.1]

end PartB

section PartB2

variable {A M W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

/-- Conjugated Lie action. -/
def conjHom (t : M ≃ₗ[A] Bundle A W) (p : L →ₗ⁅ℂ⁆ Module.End ℂ M) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (Bundle A W) where
  toFun x := (t.restrictScalars ℂ).toLinearMap ∘ₗ p x ∘ₗ (t.symm.restrictScalars ℂ).toLinearMap
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    simp [map_add]
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      RingHom.id_apply, LinearEquiv.restrictScalars_apply]
    rw [map_smul, LinearMap.smul_apply]
    exact map_smul (t.restrictScalars ℂ) c _
  map_lie' := by
    intro x y
    refine LinearMap.ext fun v => ?_
    rw [LieHom.map_lie]
    simp only [end_lie, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
      LinearEquiv.symm_apply_apply, map_sub]

theorem conjHom_apply (t : M ≃ₗ[A] Bundle A W) (p : L →ₗ⁅ℂ⁆ Module.End ℂ M) (x : L)
    (v : Bundle A W) : conjHom t p x v = t (p x (t.symm v)) := rfl

theorem partB (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
      (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (q : M →ₗ[ℂ] W) [Module.Free A M]
      (hd : ∀ x a, e (d x a) = 0) (hq : PresentsFiber e q)
      (p : L →ₗ⁅ℂ⁆ Module.End ℂ M)
      (hp1 : ∀ x a m, p x (a • m) = d x a • m + a • p x m)
      (hp2 : ∀ x m, q (p x m) = s x (q m)) :
        ∃ (t : M ≃ₗ[A] Bundle A W) (b : Cocycles e d s),
          (∀ m, fiber e (t m) = q m) ∧
          (∀ x m, t (p x m) = twisted d s b.oneForm x (t m)) ∧
          (∀ {ι : Type} (B : Module.Basis ι ℂ (Bundle A W)),
            (∃ g : Bundle A W ≃ₗ[ℂ] M, ∀ x v, g (diagonal d s x v) = p x (g v)) ↔
              ColumnCriterion B (diagonal d s) (twisted d s b.oneForm)) := by
  let bM := Module.Free.chooseBasis A M
  let t := triv e q hq bM
  have ht : ∀ m, fiber e (t m) = q m := fiber_triv e q hq bM
  let act : Action e d s :=
    { rep := conjHom t p
      leibniz := by
        intro x a v
        rw [conjHom_apply, conjHom_apply, map_smul, hp1, map_add, map_smul, map_smul,
          LinearEquiv.apply_symm_apply]
      reduction := by
        intro x v
        rw [conjHom_apply, ht, hp2, ← ht, LinearEquiv.apply_symm_apply] }
  let b := ofAction d s hd act
  have hb : ∀ x v, twisted d s b.oneForm x v = t (p x (t.symm v)) := by
    intro x v
    rw [twisted_ofAction]
    rfl
  refine ⟨t, b, ht, ?_, ?_⟩
  · intro x m
    rw [hb, LinearEquiv.symm_apply_apply]
  · intro ι B
    rw [← colCrit_iff]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g.trans (t.restrictScalars ℂ), fun x v => ?_⟩
      rw [hb]
      simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
        LinearEquiv.symm_apply_apply, hg]
    · rintro ⟨g, hg⟩
      refine ⟨g.trans (t.symm.restrictScalars ℂ), fun x v => ?_⟩
      have h := hg x v
      rw [hb] at h
      simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, h,
        LinearEquiv.symm_apply_apply]

end PartB2

section PartC

theorem smul_top_map {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (f : M → M) (hf0 : ∀ x y, f (x + y) = f x + f y) (hfs : ∀ (a : A) m, f (a • m) = a • f m)
    (N : Submodule A M) (hN : ∀ m, f m ∈ N) (J : Ideal A) (v : M)
    (hv : v ∈ J • (⊤ : Submodule A M)) : f v ∈ J • N := by
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha n _
    rw [hfs]
    exact Submodule.smul_mem_smul ha (hN n)
  · intro x y hx hy
    rw [hf0]
    exact Submodule.add_mem _ hx hy

theorem partC {A M W L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
      [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
      [Module.Free A M] [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]
      (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) (hL : Perfect L)
      (p : L →ₗ⁅ℂ⁆ Module.End ℂ M)
      (hlin : ∀ (x : L) (a : A) (m : M), p x (a • m) = a • p x m)
      (h0 : ∀ x m, q (p x m) = 0) : ∀ x m, p x m = 0 := by
  set I := RingHom.ker e.toRingHom with hI
  have key : ∀ n : ℕ, ∀ x m, p x m ∈ I ^ (n + 1) • (⊤ : Submodule A M) := by
    intro n
    induction n with
    | zero =>
      intro x m
      rw [zero_add, pow_one]
      exact (hq.2.2 _).mp (h0 x m)
    | succ n ih =>
      intro x
      have hx : x ∈ Submodule.span ℂ (Set.range fun xy : L × L => ⁅xy.1, xy.2⁆) := by
        rw [hL]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨y, z⟩, rfl⟩ m
        rw [LieHom.map_lie, end_lie, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply]
        have h1 : ∀ y z, p y (p z m) ∈ I ^ (n + 1 + 1) • (⊤ : Submodule A M) := by
          intro y z
          have := smul_top_map (p y) (fun a b => map_add _ a b) (hlin y)
            (I • (⊤ : Submodule A M)) (fun m' => by
              have := (hq.2.2 _).mp (h0 y m')
              exact this) (I ^ (n + 1)) (p z m) (ih z m)
          rw [← Submodule.mul_smul, ← pow_succ] at this
          exact this
        exact Submodule.sub_mem _ (h1 y z) (h1 z y)
      · intro m
        rw [map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      · intro y z _ _ hy hz m
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ (hy m) (hz m)
      · intro c y _ hy m
        rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul A c]
        exact Submodule.smul_of_tower_mem _ _ (hy m)
  have hItop : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, hI, RingHom.mem_ker]
    simp
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain I hItop
  intro x m
  let bM := Module.Free.chooseBasis A M
  apply bM.repr.injective
  ext k
  rw [map_zero, Finsupp.zero_apply]
  have hmem : bM.repr (p x m) k ∈ ⨅ i : ℕ, I ^ i := by
    rw [Ideal.mem_iInf]
    intro i
    cases i with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n => exact coord_mem bM _ _ (key n x m) k
  rw [hbot] at hmem
  exact hmem

end PartC

section PartDE

theorem presents_self {A : Type} [CommRing A] [Algebra ℂ A] (e : A →ₐ[ℂ] ℂ) :
    PresentsFiber e e.toLinearMap := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨algebraMap ℂ A c, by simp⟩
  · intro a m
    simp
  · intro m
    constructor
    · intro hm
      have : m • (1 : A) ∈ RingHom.ker e.toRingHom • (⊤ : Submodule A A) :=
        Submodule.smul_mem_smul (by rw [RingHom.mem_ker]; exact hm) Submodule.mem_top
      simpa using this
    · intro hm
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro a ha n _
        have ha' : e a = 0 := ha
        simp [ha']
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]

/-- Character action. -/
def charHom {A L : Type} [CommRing A] [Algebra ℂ A] [LieRing L] [LieAlgebra ℂ L]
    (χ : L →ₗ[ℂ] ℂ) (a : A) (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) : L →ₗ⁅ℂ⁆ Module.End ℂ A where
  toFun x := χ x • LinearMap.mulLeft ℂ a
  map_add' x y := by rw [map_add, add_smul]
  map_smul' c x := by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
  map_lie' := by
    intro x y
    refine LinearMap.ext fun f => ?_
    simp only [hχ, zero_smul, end_lie, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
    simp only [Algebra.smul_def]
    ring

theorem charHom_apply {A L : Type} [CommRing A] [Algebra ℂ A] [LieRing L] [LieAlgebra ℂ L]
    (χ : L →ₗ[ℂ] ℂ) (a : A) (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) (x : L) (f : A) :
    charHom χ a hχ x f = χ x • (a * f) := rfl

theorem diagonal_zero {A L : Type} [CommRing A] [Algebra ℂ A] [LieRing L] [LieAlgebra ℂ L]
    (x : L) (v : Bundle A ℂ) :
    diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x v = 0 := by
  simp [diagonal]

theorem not_triv {A L : Type} [CommRing A] [Algebra ℂ A] [LieRing L] [LieAlgebra ℂ L]
    (χ : L →ₗ[ℂ] ℂ) (a : A) (hχ : ∀ x y : L, χ ⁅x, y⁆ = 0) (x : L) (hx : χ x ≠ 0)
    (ha : a ≠ 0) :
    ¬ ∃ g : A ≃ₗ[ℂ] Bundle A ℂ,
      ∀ x f, g (charHom χ a hχ x f) =
        diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x (g f) := by
  rintro ⟨g, hg⟩
  have h := hg x 1
  rw [diagonal_zero, LinearEquiv.map_eq_zero_iff, charHom_apply, mul_one] at h
  have h2 := congrArg (fun z => (χ x)⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ hx, one_smul, smul_zero] at h2
  exact ha h2

theorem partD {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
      [LieRing L] [LieAlgebra ℂ L] (e : A →ₐ[ℂ] ℂ) (a : A) (hea : e a = 0) (ha : a ≠ 0) :
      (Perfect L ↔
        ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ A,
          (∀ x b f, p x (b * f) = b * p x f) →
          (∀ x f, e (p x f) = 0) →
          ∃ g : A ≃ₗ[ℂ] Bundle A ℂ,
            ∀ x f, g (p x f) =
              diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x
                (g f)) := by
  constructor
  · intro hL p hlin he
    have hz := partC (W := ℂ) e e.toLinearMap (presents_self e) hL p
      (fun x b f => hlin x b f) (fun x f => he x f)
    refine ⟨(TensorProduct.rid ℂ A).symm, fun x f => ?_⟩
    rw [diagonal_zero, hz, map_zero]
  · intro h
    by_contra hL
    obtain ⟨χ, hχ0, hχ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hL)
    have hχb : ∀ x y : L, χ ⁅x, y⁆ = 0 := by
      intro x y
      exact LinearMap.mem_ker.mp (hχ (Submodule.subset_span ⟨(x, y), rfl⟩))
    obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hχ0 (LinearMap.ext hne)
    apply not_triv χ a hχb x hx ha
    apply h
    · intro y b f
      rw [charHom_apply, charHom_apply]
      simp only [Algebra.smul_def]
      ring
    · intro y f
      rw [charHom_apply, map_smul, map_mul, hea, zero_mul, smul_zero]

theorem partE :
    ((∀ x y : ℂ, ⁅x, y⁆ = 0) ∧
      PresentsFiber lineOrigin lineOrigin.toLinearMap ∧
      ∃ p : ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Polynomial ℂ),
        (∀ (x : ℂ) (f : Polynomial ℂ), p x f = x • (Polynomial.X * f)) ∧
        (∀ (x : ℂ) (a f : Polynomial ℂ), p x (a • f) = a • p x f) ∧
        (∀ x f, lineOrigin (p x f) = 0) ∧
        ¬ ∃ g : Polynomial ℂ ≃ₗ[ℂ] Bundle (Polynomial ℂ) ℂ,
          ∀ x f, g (p x f) =
            diagonal (0 : ℂ →ₗ⁅ℂ⁆ Derivation ℂ (Polynomial ℂ) (Polynomial ℂ))
              (0 : ℂ →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x (g f)) := by
  have hbr : ∀ x y : ℂ, ⁅x, y⁆ = 0 := by
    intro x y
    show x * y - y * x = 0
    ring
  refine ⟨hbr, presents_self _, charHom LinearMap.id Polynomial.X hbr, fun x f => rfl, ?_, ?_,
    not_triv LinearMap.id Polynomial.X hbr 1 one_ne_zero Polynomial.X_ne_zero⟩
  · intro x a f
    rw [charHom_apply, charHom_apply]
    simp only [Algebra.smul_def, LinearMap.id_apply]
    ring
  · intro x f
    rw [charHom_apply]
    simp [lineOrigin]

end PartDE



theorem solution' : type_of% @OMA.S_mo_423714.main := by
  refine ⟨?_, ?_, ?_, ?_, partE⟩
  · intro A W L _ _ _ _ _ _ e d s hd
    exact partA e d s hd
  · intro A M W L _ _ _ _ _ _ _ _ _ _ _ e d s q hd hq p hp1 hp2
    exact partB e d s q hd hq p hp1 hp2
  · intro A M W L _ _ _ _ _ _ _ _ _ _ _ _ _ e q hq hL p hlin h0
    exact partC e q hq hL p hlin h0
  · intro A L _ _ _ _ _ _ e a hea ha
    exact partD e a hea ha

end

end OMA.S_mo_423714

theorem OMA.solution : type_of% @OMA.S_mo_423714.main := OMA.S_mo_423714.solution'
