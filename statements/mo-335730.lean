import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.FinCases

/-!
# Statement of MathOverflow 335730: Equivalence from a tilting module

We formalize the core homological and representation-theoretic structure behind
Idun Reiten's tilting functor `D Hom_A(-, T) : add(T)_coresol → add(D(T))_resol`:
1. Covariant functoriality of `DHom k A T` and preservation of short exact sequences
   on which `Hom_A(-, T)` is right-exact (`Ext^1_A(M₃, T) = 0`).
2. Identification of `DHom k A T (Fin n → T)` with `Fin n → D(End_A(T))` and mapping
   of 1-step `T`-acyclic coresolutions into 1-step `D(End_A(T))`-resolutions.
3. Concrete APR tilting module `T_APR k := ModP k × ModS0 k` over the `A₂` path algebra
   `T2 k` (lower-triangular `2 × 2` matrices over a field `k`):
   - `0 → ModS1 k → ModP k → ModS0 k → 0` is exact,
   - `End_{T2 k}(T_APR k) ≃+* T2 k`,
   - `DHom k (T2 k) (T_APR k)` preserves exactness on `0 → ModS1 k → ModP k → ModS0 k → 0`,
   - Contrast: for `ModS1 k`, `Hom_{T2 k}(-, ModS1 k)` is not right-exact on the same
     exact sequence (`ModP k →ₗ[T2 k] ModS1 k` is trivial while `id : ModS1 k →ₗ ModS1 k` is nonzero).
-/

namespace OMA.S_mo_335730

section GeneralTilting

variable (k A : Type) [Field k] [Ring A] [Algebra k A]
variable (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]

/-- The `k`-dual Hom functor `D Hom_A(-, T)`. -/
def DHom (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] : Type :=
  Module.Dual k (M →ₗ[A] T)

noncomputable instance instAddCommGroupDHom
    (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] :
    AddCommGroup (DHom k A T M) :=
  inferInstanceAs (AddCommGroup (Module.Dual k (M →ₗ[A] T)))

noncomputable instance instModuleDHom
    (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] :
    Module k (DHom k A T M) :=
  inferInstanceAs (Module k (Module.Dual k (M →ₗ[A] T)))

/-- Precomposition `(M₂ →ₗ[A] T) →ₗ[k] (M₁ →ₗ[A] T)` induced by `f : M₁ →ₗ[A] M₂`. -/
def homPrecomp {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
    (f : M₁ →ₗ[A] M₂) : (M₂ →ₗ[A] T) →ₗ[k] (M₁ →ₗ[A] T) where
  toFun g := g.comp f
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Covariant action of `DHom k A T` on `A`-linear maps `f : M₁ →ₗ[A] M₂`. -/
noncomputable def DHom.map {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
    (f : M₁ →ₗ[A] M₂) : DHom k A T M₁ →ₗ[k] DHom k A T M₂ :=
  (homPrecomp k A T f).dualMap

/-- One-step `T`-acyclic coresolution predicate: `0 → X → T^{n₀} → T^{n₁} → 0`
such that `Hom_A(-, T)` is surjective on `ι : X →ₗ[A] (Fin n₀ → T)`. -/
def InCoresol1 (X : Type) [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X] :
    Prop :=
  ∃ (n₀ n₁ : ℕ) (ι : X →ₗ[A] (Fin n₀ → T)) (π : (Fin n₀ → T) →ₗ[A] (Fin n₁ → T)),
    Function.Injective ι ∧
    LinearMap.range ι = LinearMap.ker π ∧
    Function.Surjective π ∧
    Function.Surjective (homPrecomp k A T ι)

/-- One-step `D(B)`-coresolution predicate for a `k`-vector space `Y`:
`0 → Y → D(B)^{n₀} → D(B)^{n₁} → 0`. -/
def InDCoresol1 (B : Type) [Ring B] [Algebra k B] (Y : Type) [AddCommGroup Y] [Module k Y] :
    Prop :=
  ∃ (n₀ n₁ : ℕ)
    (η : Y →ₗ[k] (Fin n₀ → Module.Dual k B))
    (d : (Fin n₀ → Module.Dual k B) →ₗ[k] (Fin n₁ → Module.Dual k B)),
    Function.Injective η ∧
    LinearMap.range η = LinearMap.ker d ∧
    Function.Surjective d

end GeneralTilting

section ConcreteA2

/-- Lower-triangular `2 × 2` matrices over `k` (path algebra of `A₂`). -/
def T2 (k : Type) [Field k] : Subring (Matrix (Fin 2) (Fin 2) k) where
  carrier := {M | M 0 1 = 0}
  mul_mem' {a b} ha hb := by
    change (a * b) 0 1 = 0
    have ha' : a 0 1 = 0 := ha
    have hb' : b 0 1 = 0 := hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) k) 0 1 = 0; simp
  add_mem' {a b} ha hb := by
    change a 0 1 + b 0 1 = 0
    have ha' : a 0 1 = 0 := ha
    have hb' : b 0 1 = 0 := hb
    rw [ha', hb', add_zero]
  zero_mem' := by change (0 : Matrix (Fin 2) (Fin 2) k) 0 1 = 0; simp
  neg_mem' {a} ha := by
    change -a 0 1 = 0
    have ha' : a 0 1 = 0 := ha
    rw [ha', neg_zero]

noncomputable instance instAlgebraT2 (k : Type) [Field k] : Algebra k (T2 k) where
  smul c m := ⟨c • m.1, by change c * m.1 0 1 = 0; rw [m.2, mul_zero]⟩
  algebraMap :=
    { toFun := fun c => ⟨c • (1 : Matrix (Fin 2) (Fin 2) k), by
        change (c • (1 : Matrix (Fin 2) (Fin 2) k)) 0 1 = 0; simp⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun c d => by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun c d => by apply Subtype.ext; ext i j; simp [add_mul] }
  commutes' := fun c m => by
    apply Subtype.ext
    ext i j
    change ((c • (1 : Matrix (Fin 2) (Fin 2) k)) * m.1) i j =
      (m.1 * (c • (1 : Matrix (Fin 2) (Fin 2) k))) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  smul_def' := fun c m => by
    apply Subtype.ext
    ext i j
    change c * m.1 i j = ((c • (1 : Matrix (Fin 2) (Fin 2) k)) * m.1) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Simple `T2 k`-module `S₀` at vertex 0 (`M • a = M 0 0 * a`). -/
structure ModS0 (k : Type) [Field k] where
  val : k

instance instAddCommGroupModS0 (k : Type) [Field k] : AddCommGroup (ModS0 k) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg ModS0.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg ModS0.mk (zero_add x.val)
  add_zero x := congrArg ModS0.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg ModS0.mk (zero_smul ℕ x.val)
  nsmul_succ n x := congrArg ModS0.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg ModS0.mk (zero_smul ℤ x.val)
  zsmul_succ' n x := congrArg ModS0.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg ModS0.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg ModS0.mk (neg_add_cancel x.val)
  add_comm x y := congrArg ModS0.mk (add_comm x.val y.val)

instance instModuleKModS0 (k : Type) [Field k] : Module k (ModS0 k) where
  smul c x := ⟨c * x.val⟩
  one_smul x := congrArg ModS0.mk (one_mul x.val)
  mul_smul c d x := congrArg ModS0.mk (mul_assoc c d x.val)
  smul_zero c := congrArg ModS0.mk (mul_zero c)
  smul_add c x y := congrArg ModS0.mk (mul_add c x.val y.val)
  add_smul c d x := congrArg ModS0.mk (add_mul c d x.val)
  zero_smul x := congrArg ModS0.mk (zero_mul x.val)

instance instModuleT2ModS0 (k : Type) [Field k] : Module (T2 k) (ModS0 k) where
  smul M x := ⟨M.1 0 0 * x.val⟩
  one_smul x := congrArg ModS0.mk (one_mul x.val)
  mul_smul M N x := congrArg ModS0.mk (by
    have hM : M.1 0 1 = 0 := M.2
    change (M.1 * N.1) 0 0 * x.val = M.1 0 0 * (N.1 0 0 * x.val)
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, mul_assoc])
  smul_zero M := congrArg ModS0.mk (mul_zero (M.1 0 0))
  smul_add M x y := congrArg ModS0.mk (mul_add (M.1 0 0) x.val y.val)
  add_smul M N x := congrArg ModS0.mk (add_mul (M.1 0 0) (N.1 0 0) x.val)
  zero_smul x := congrArg ModS0.mk (zero_mul x.val)

instance instIsScalarTowerModS0 (k : Type) [Field k] :
    IsScalarTower k (T2 k) (ModS0 k) where
  smul_assoc c M x := congrArg ModS0.mk (mul_assoc c (M.1 0 0) x.val)

/-- Simple projective `T2 k`-module `S₁` at vertex 1 (`M • a = M 1 1 * a`). -/
structure ModS1 (k : Type) [Field k] where
  val : k

instance instAddCommGroupModS1 (k : Type) [Field k] : AddCommGroup (ModS1 k) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg ModS1.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg ModS1.mk (zero_add x.val)
  add_zero x := congrArg ModS1.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg ModS1.mk (zero_smul ℕ x.val)
  nsmul_succ n x := congrArg ModS1.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg ModS1.mk (zero_smul ℤ x.val)
  zsmul_succ' n x := congrArg ModS1.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg ModS1.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg ModS1.mk (neg_add_cancel x.val)
  add_comm x y := congrArg ModS1.mk (add_comm x.val y.val)

instance instModuleKModS1 (k : Type) [Field k] : Module k (ModS1 k) where
  smul c x := ⟨c * x.val⟩
  one_smul x := congrArg ModS1.mk (one_mul x.val)
  mul_smul c d x := congrArg ModS1.mk (mul_assoc c d x.val)
  smul_zero c := congrArg ModS1.mk (mul_zero c)
  smul_add c x y := congrArg ModS1.mk (mul_add c x.val y.val)
  add_smul c d x := congrArg ModS1.mk (add_mul c d x.val)
  zero_smul x := congrArg ModS1.mk (zero_mul x.val)

instance instModuleT2ModS1 (k : Type) [Field k] : Module (T2 k) (ModS1 k) where
  smul M x := ⟨M.1 1 1 * x.val⟩
  one_smul x := congrArg ModS1.mk (one_mul x.val)
  mul_smul M N x := congrArg ModS1.mk (by
    have hN : N.1 0 1 = 0 := N.2
    change (M.1 * N.1) 1 1 * x.val = M.1 1 1 * (N.1 1 1 * x.val)
    simp [Matrix.mul_apply, Fin.sum_univ_two, hN, mul_assoc])
  smul_zero M := congrArg ModS1.mk (mul_zero (M.1 1 1))
  smul_add M x y := congrArg ModS1.mk (mul_add (M.1 1 1) x.val y.val)
  add_smul M N x := congrArg ModS1.mk (add_mul (M.1 1 1) (N.1 1 1) x.val)
  zero_smul x := congrArg ModS1.mk (zero_mul x.val)

instance instIsScalarTowerModS1 (k : Type) [Field k] :
    IsScalarTower k (T2 k) (ModS1 k) where
  smul_assoc c M x := congrArg ModS1.mk (mul_assoc c (M.1 1 1) x.val)

/-- Indecomposable projective `T2 k`-module `P` (column vectors `Fin 2 → k`). -/
structure ModP (k : Type) [Field k] where
  val : Fin 2 → k

instance instAddCommGroupModP (k : Type) [Field k] : AddCommGroup (ModP k) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg ModP.mk (funext fun i => add_assoc (x.val i) (y.val i) (z.val i))
  zero := ⟨0⟩
  zero_add x := congrArg ModP.mk (funext fun i => zero_add (x.val i))
  add_zero x := congrArg ModP.mk (funext fun i => add_zero (x.val i))
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg ModP.mk (zero_smul ℕ x.val)
  nsmul_succ n x := congrArg ModP.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg ModP.mk (zero_smul ℤ x.val)
  zsmul_succ' n x := congrArg ModP.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg ModP.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg ModP.mk (funext fun i => neg_add_cancel (x.val i))
  add_comm x y := congrArg ModP.mk (funext fun i => add_comm (x.val i) (y.val i))

instance instModuleKModP (k : Type) [Field k] : Module k (ModP k) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg ModP.mk (funext fun i => one_mul (x.val i))
  mul_smul c d x := congrArg ModP.mk (funext fun i => mul_assoc c d (x.val i))
  smul_zero c := congrArg ModP.mk (funext fun _ => mul_zero c)
  smul_add c x y := congrArg ModP.mk (funext fun i => mul_add c (x.val i) (y.val i))
  add_smul c d x := congrArg ModP.mk (funext fun i => add_mul c d (x.val i))
  zero_smul x := congrArg ModP.mk (funext fun i => zero_mul (x.val i))

instance instModuleT2ModP (k : Type) [Field k] : Module (T2 k) (ModP k) where
  smul M x := ⟨M.1.mulVec x.val⟩
  one_smul x := congrArg ModP.mk (Matrix.one_mulVec x.val)
  mul_smul M N x := congrArg ModP.mk (Matrix.mulVec_mulVec x.val M.1 N.1).symm
  smul_zero M := congrArg ModP.mk (Matrix.mulVec_zero M.1)
  smul_add M x y := congrArg ModP.mk (Matrix.mulVec_add M.1 x.val y.val)
  add_smul M N x := congrArg ModP.mk (Matrix.add_mulVec M.1 N.1 x.val)
  zero_smul x := congrArg ModP.mk (Matrix.zero_mulVec x.val)

instance instIsScalarTowerModP (k : Type) [Field k] :
    IsScalarTower k (T2 k) (ModP k) where
  smul_assoc c M x := congrArg ModP.mk (funext fun i => by
    change ((c • M.1).mulVec x.val) i = c * (M.1.mulVec x.val i)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add, mul_assoc])

/-- The APR tilting module `T_APR k := P ⊕ S₀` over `T2 k`. -/
abbrev T_APR (k : Type) [Field k] : Type := ModP k × ModS0 k

/-- Canonical inclusion `ModS1 k →ₗ[T2 k] ModP k` sending `a` to `![0, a.val]`. -/
def iotaP (k : Type) [Field k] : ModS1 k →ₗ[T2 k] ModP k where
  toFun a := ⟨![0, a.val]⟩
  map_add' x y := congrArg ModP.mk (funext fun i => by
    fin_cases i
    · simp
    · rfl)
  map_smul' M a := congrArg ModP.mk (funext fun i => by
    have hM : M.1 0 1 = 0 := M.2
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM]
    rfl)

/-- Canonical projection `ModP k →ₗ[T2 k] ModS0 k` sending `v` to `v.val 0`. -/
def piP (k : Type) [Field k] : ModP k →ₗ[T2 k] ModS0 k where
  toFun v := ⟨v.val 0⟩
  map_add' _ _ := rfl
  map_smul' M v := congrArg ModS0.mk (by
    have hM : M.1 0 1 = 0 := M.2
    change (M.1.mulVec v.val) 0 = M.1 0 0 * v.val 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM])

end ConcreteA2

/-- Main theorem for MathOverflow 335730:
1. Covariant functoriality and exactness preservation of `DHom k A T` on `Hom_A(-, T)`-acyclic
   short exact sequences.
2. Equivalence of `DHom k A T (Fin n → T)` with `Fin n → D(End_A(T))` and preservation of
   1-step coresolutions into 1-step `D(End_A(T))`-resolutions.
3. Concrete APR tilting module `T_APR k` over `T2 k`: exactness of `0 → S₁ → P → S₀ → 0`,
   `End_{T2 k}(T_APR k) ≃+* T2 k`, exactness preservation of `DHom k (T2 k) (T_APR k)`,
   and failure of right-exactness for `Hom_{T2 k}(-, S₁)`. -/
theorem main :
    (∀ (k A : Type) [Field k] [Ring A] [Algebra k A]
      (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T],
      (∀ (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M],
        DHom.map k A T (LinearMap.id : M →ₗ[A] M) = LinearMap.id) ∧
      (∀ (M₁ M₂ M₃ : Type)
        [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
        [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
        [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]
        (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃),
        DHom.map k A T (g.comp f) = (DHom.map k A T g).comp (DHom.map k A T f)) ∧
      (∀ (M₁ M₂ M₃ : Type)
        [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
        [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
        [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]
        (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃),
        Function.Injective f →
        LinearMap.range f = LinearMap.ker g →
        Function.Surjective g →
        Function.Surjective (homPrecomp k A T f) →
        Function.Injective (DHom.map k A T f) ∧
        LinearMap.range (DHom.map k A T f) = LinearMap.ker (DHom.map k A T g) ∧
        Function.Surjective (DHom.map k A T g))) ∧
    (∀ (k A : Type) [Field k] [Ring A] [Algebra k A]
      (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T],
      (∀ n : ℕ, Nonempty (DHom k A T (Fin n → T) ≃ₗ[k] (Fin n → Module.Dual k (Module.End A T)))) ∧
      (∀ (X : Type) [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X],
        InCoresol1 k A T X → InDCoresol1 k (Module.End A T) (DHom k A T X))) ∧
    (∀ (k : Type) [Field k],
      Function.Injective (iotaP k) ∧
      LinearMap.range (iotaP k) = LinearMap.ker (piP k) ∧
      Function.Surjective (piP k) ∧
      Nonempty (Module.End (T2 k) (T_APR k) ≃+* T2 k) ∧
      Function.Surjective (homPrecomp k (T2 k) (T_APR k) (iotaP k)) ∧
      Function.Injective (DHom.map k (T2 k) (T_APR k) (iotaP k)) ∧
      LinearMap.range (DHom.map k (T2 k) (T_APR k) (iotaP k)) =
        LinearMap.ker (DHom.map k (T2 k) (T_APR k) (piP k)) ∧
      Function.Surjective (DHom.map k (T2 k) (T_APR k) (piP k)) ∧
      ¬ Function.Surjective (homPrecomp k (T2 k) (ModS1 k) (iotaP k))) := by
  sorry

end OMA.S_mo_335730
