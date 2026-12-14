import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MathOverflow 87893: Category of Modules over a coPoisson-Bialgebra

Let $k$ be an arbitrary commutative ring and $(H, \Delta, \pi)$ a cocommutative coPoisson-bialgebra
over $k$ (so $\Delta : H \to_k H \otimes_k H$ is a cocommutative algebra homomorphism and
$\pi : H \to_k H \otimes_k H$ is a skew-symmetric $\Delta$-derivation:
$\tau \circ \pi = -\pi$ and $\pi(ab) = \Delta(a)\pi(b) + \pi(a)\Delta(b)$).

Passing to the dual-number ring $k[h]/(h^2)$, the deformed coproduct $\Delta' = \Delta + h\pi$
equips $X[h] \hat{\otimes}_{k[h]} Y[h] \cong (X \otimes_k Y) \oplus h(X \otimes_k Y)$ with a
deformed $H[h]$-module structure for any two left $H$-modules $X, Y$. We formalize and prove:
1. **Deformed $H[h]$-module structure**: $\Delta' = \Delta + h\pi$ is multiplicative on $H[h]$
   and induces a well-defined $H$-module action on $X[h] \hat{\otimes} Y[h]$ commuting with $h$
   (with $h^2 = 0$).
2. **Exactness without flatness (for arbitrary commutative ring $k$)**: Even when $- \otimes_k Y$
   is merely right exact (not exact), the sequence
   $$0 \to X \otimes_k Y \xrightarrow{\iota} X[h] \hat{\otimes} Y[h] \xrightarrow{p} X \otimes_k Y \to 0$$
   is exact in the category of $H$-modules (and split exact as $k$-modules, mirroring the fact that
   $0 \to X \to X[h] \to X \to 0$ is split exact in $\mathcal{M}$ and hence preserved by any
   additive / right-exact functor $- \otimes_k Y$).
3. **Coboundary characterization**: The $H$-module extension $X[h] \hat{\otimes} Y[h]$ splits if
   and only if the $1$-cocycle $a \mapsto \pi(a) \cdot (-)$ on $X \otimes_k Y$ is a coboundary
   $a \mapsto \Delta(a) \cdot \sigma(-) - \sigma(\Delta(a) \cdot (-))$ for some $k$-linear
   $\sigma : X \otimes_k Y \to_k X \otimes_k Y$.
4. **Antisymmetry $\epsilon(X, Y) + \epsilon(Y, X) = 0$ in $\mathrm{Ext}^1_H(X \otimes_k Y, X \otimes_k Y)$**:
   Transporting $Y[h] \hat{\otimes} X[h]$ along the symmetric braiding
   $b : X \otimes_k Y \xrightarrow{\sim} Y \otimes_k X$, the Baer sum of the extensions
   $E(X, Y)$ and $b^*(E(Y, X))$ is canonically split as an $H$-module extension.
-/

namespace OMA.S_mo_87893

open scoped TensorProduct

/-- A cocommutative coPoisson-bialgebra structure `(Δ, π)` on a `k`-algebra `H`:
`Δ : H →ₐ[k] H ⊗[k] H` is a cocommutative algebra homomorphism and
`π : H →ₗ[k] H ⊗[k] H` is a skew-symmetric `Δ`-derivation. -/
structure CoPoissonBialgebra (k H : Type) [CommRing k] [Ring H] [Algebra k H] : Type where
  Δ : H →ₐ[k] (H ⊗[k] H)
  cocomm : ∀ a : H, TensorProduct.comm k H H (Δ a) = Δ a
  π : H →ₗ[k] (H ⊗[k] H)
  skew : ∀ a : H, TensorProduct.comm k H H (π a) = -π a
  leibniz : ∀ a b : H, π (a * b) = Δ a * π b + π a * Δ b

/-- The canonical action of `H ⊗[k] H` on `X ⊗[k] Y` given by
`(a₁ ⊗ₜ a₂) • (x ⊗ₜ y) = (a₁ • x) ⊗ₜ (a₂ • y)`. -/
def actTensor {k H X Y : Type} [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    (H ⊗[k] H) →ₗ[k] ((X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y)) :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun a₂ =>
            TensorProduct.map
              { toFun := fun x => a₁ • x
                map_add' := fun x₁ x₂ => smul_add a₁ x₁ x₂
                map_smul' := fun r x => smul_algebra_smul_comm r a₁ x }
              { toFun := fun y => a₂ • y
                map_add' := fun y₁ y₂ => smul_add a₂ y₁ y₂
                map_smul' := fun r y => smul_algebra_smul_comm r a₂ y }
          map_add' := fun a₂ b₂ => by
            apply TensorProduct.ext'
            intro x y
            simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, add_smul, TensorProduct.tmul_add]
          map_smul' := fun r a₂ => by
            apply TensorProduct.ext'
            intro x y
            simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.map_tmul,
              LinearMap.coe_mk, AddHom.coe_mk, smul_assoc, TensorProduct.tmul_smul] }
      map_add' := fun a₁ b₁ => by
        apply LinearMap.ext
        intro a₂
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.coe_mk,
          AddHom.coe_mk, add_smul, TensorProduct.add_tmul]
      map_smul' := fun r a₁ => by
        apply LinearMap.ext
        intro a₂
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.map_tmul,
          LinearMap.coe_mk, AddHom.coe_mk, smul_assoc, TensorProduct.smul_tmul'] }

/-- The undeformed `H`-module structure on `X ⊗[k] Y` induced by the coproduct `Δ`. -/
structure UndefTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] : Type where
  val : X ⊗[k] Y

instance instAddCommGroupUndefTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    AddCommGroup (UndefTensor B X Y) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := congrArg UndefTensor.mk (add_assoc _ _ _)
  zero_add _ := congrArg UndefTensor.mk (zero_add _)
  add_zero _ := congrArg UndefTensor.mk (add_zero _)
  nsmul_zero _ := congrArg UndefTensor.mk (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg UndefTensor.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg UndefTensor.mk (zero_smul ℤ _)
  zsmul_succ' _ _ := congrArg UndefTensor.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg UndefTensor.mk (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := congrArg UndefTensor.mk (sub_eq_add_neg _ _)
  neg_add_cancel _ := congrArg UndefTensor.mk (neg_add_cancel _)
  add_comm _ _ := congrArg UndefTensor.mk (add_comm _ _)

instance instModuleKUndefTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Module k (UndefTensor B X Y) where
  smul r u := ⟨r • u.val⟩
  one_smul _ := congrArg UndefTensor.mk (one_smul k _)
  mul_smul _ _ _ := congrArg UndefTensor.mk (mul_smul _ _ _)
  smul_zero _ := congrArg UndefTensor.mk (smul_zero _)
  smul_add _ _ _ := congrArg UndefTensor.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg UndefTensor.mk (add_smul _ _ _)
  zero_smul _ := congrArg UndefTensor.mk (zero_smul k _)

instance instModuleHUndefTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Module H (UndefTensor B X Y) := by
  have act_mul : ∀ (p q : H ⊗[k] H) (u : X ⊗[k] Y),
      actTensor (p * q) u = actTensor p (actTensor q u) := by
    intro p q u
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            TensorProduct.map_tmul, mul_smul]
        | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | add q₁ q₂ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    | add p₁ p₂ ih₁ ih₂ => simp only [add_mul, map_add, LinearMap.add_apply, ih₁, ih₂]
  have act_one : ∀ u : X ⊗[k] Y, actTensor (1 : H ⊗[k] H) u = u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.one_def]
      simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, one_smul]
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  exact
    { smul := fun a u => ⟨actTensor (B.Δ a) u.val⟩
      one_smul := fun u => congrArg UndefTensor.mk (by rw [map_one, act_one])
      mul_smul := fun a b u => congrArg UndefTensor.mk (by
        change actTensor (B.Δ (a * b)) u.val = actTensor (B.Δ a) (actTensor (B.Δ b) u.val)
        rw [map_mul, act_mul])
      smul_zero := fun a => congrArg UndefTensor.mk (map_zero _)
      smul_add := fun a u v => congrArg UndefTensor.mk (map_add _ _ _)
      add_smul := fun a b u => congrArg UndefTensor.mk (by
        change actTensor (B.Δ (a + b)) u.val = actTensor (B.Δ a) u.val + actTensor (B.Δ b) u.val
        rw [map_add, map_add, LinearMap.add_apply])
      zero_smul := fun u => congrArg UndefTensor.mk (by rw [map_zero, map_zero, LinearMap.zero_apply]) }

/-- The deformed `H[h]`-module `X[h] ⊗̂_{k[h]} Y[h]`, with underlying `k`-module
`(X ⊗[k] Y) × (X ⊗[k] Y)`, endomorphism `h(u, v) = (0, u)`, and deformed `H`-action
`a • (u, v) = (Δ(a) • u, Δ(a) • v + π(a) • u)`. -/
structure DeformedTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] : Type where
  fst : X ⊗[k] Y
  snd : X ⊗[k] Y

instance instAddCommGroupDeformedTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    AddCommGroup (DeformedTensor B X Y) where
  add u v := ⟨u.fst + v.fst, u.snd + v.snd⟩
  zero := ⟨0, 0⟩
  neg u := ⟨-u.fst, -u.snd⟩
  sub u v := ⟨u.fst - v.fst, u.snd - v.snd⟩
  nsmul n u := ⟨n • u.fst, n • u.snd⟩
  zsmul n u := ⟨n • u.fst, n • u.snd⟩
  add_assoc _ _ _ := congrArg₂ DeformedTensor.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := congrArg₂ DeformedTensor.mk (zero_add _) (zero_add _)
  add_zero _ := congrArg₂ DeformedTensor.mk (add_zero _) (add_zero _)
  nsmul_zero _ := congrArg₂ DeformedTensor.mk (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg₂ DeformedTensor.mk (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := congrArg₂ DeformedTensor.mk (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' _ _ := congrArg₂ DeformedTensor.mk (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg₂ DeformedTensor.mk (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := congrArg₂ DeformedTensor.mk (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := congrArg₂ DeformedTensor.mk (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := congrArg₂ DeformedTensor.mk (add_comm _ _) (add_comm _ _)

instance instModuleKDeformedTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Module k (DeformedTensor B X Y) where
  smul r u := ⟨r • u.fst, r • u.snd⟩
  one_smul _ := congrArg₂ DeformedTensor.mk (one_smul k _) (one_smul k _)
  mul_smul _ _ _ := congrArg₂ DeformedTensor.mk (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := congrArg₂ DeformedTensor.mk (smul_zero _) (smul_zero _)
  smul_add _ _ _ := congrArg₂ DeformedTensor.mk (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := congrArg₂ DeformedTensor.mk (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := congrArg₂ DeformedTensor.mk (zero_smul k _) (zero_smul k _)

instance instModuleHDeformedTensor {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Module H (DeformedTensor B X Y) := by
  have dt_ext : ∀ {u v : DeformedTensor B X Y}, u.fst = v.fst → u.snd = v.snd → u = v := by
    intro u v h1 h2; cases u; cases v; simp only at h1 h2; subst h1 h2; rfl
  have act_mul : ∀ (p q : H ⊗[k] H) (u : X ⊗[k] Y),
      actTensor (p * q) u = actTensor p (actTensor q u) := by
    intro p q u
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            TensorProduct.map_tmul, mul_smul]
        | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | add q₁ q₂ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    | add p₁ p₂ ih₁ ih₂ => simp only [add_mul, map_add, LinearMap.add_apply, ih₁, ih₂]
  have act_one : ∀ u : X ⊗[k] Y, actTensor (1 : H ⊗[k] H) u = u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.one_def]
      simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, one_smul]
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have pi_one : B.π 1 = 0 := by
    have h := B.leibniz 1 1
    have hΔ1 : B.Δ 1 = 1 := map_one B.Δ
    rw [mul_one, hΔ1, one_mul, mul_one] at h
    have h1 : B.π 1 + B.π 1 = 0 + B.π 1 := by rw [zero_add]; exact h.symm
    exact add_right_cancel h1
  exact
    { smul := fun a u => ⟨actTensor (B.Δ a) u.fst, actTensor (B.Δ a) u.snd + actTensor (B.π a) u.fst⟩
      one_smul := fun u => dt_ext
        (by change actTensor (B.Δ 1) u.fst = u.fst; rw [map_one, act_one])
        (by change actTensor (B.Δ 1) u.snd + actTensor (B.π 1) u.fst = u.snd
            rw [map_one, act_one, pi_one, map_zero, LinearMap.zero_apply, add_zero])
      mul_smul := fun a b u => dt_ext
        (by change actTensor (B.Δ (a * b)) u.fst = actTensor (B.Δ a) (actTensor (B.Δ b) u.fst)
            rw [map_mul, act_mul])
        (by change actTensor (B.Δ (a * b)) u.snd + actTensor (B.π (a * b)) u.fst =
              actTensor (B.Δ a) (actTensor (B.Δ b) u.snd + actTensor (B.π b) u.fst) +
              actTensor (B.π a) (actTensor (B.Δ b) u.fst)
            rw [map_mul, B.leibniz, map_add, map_add, LinearMap.add_apply, act_mul, act_mul, act_mul]
            abel)
      smul_zero := fun a => dt_ext (map_zero _)
        (by change actTensor (B.Δ a) 0 + actTensor (B.π a) 0 = 0; simp)
      smul_add := fun a u v => dt_ext (map_add _ _ _) (by
        change actTensor (B.Δ a) (u.snd + v.snd) + actTensor (B.π a) (u.fst + v.fst) =
          (actTensor (B.Δ a) u.snd + actTensor (B.π a) u.fst) +
          (actTensor (B.Δ a) v.snd + actTensor (B.π a) v.fst)
        rw [map_add, map_add]; abel)
      add_smul := fun a b u => dt_ext
        (by change actTensor (B.Δ (a + b)) u.fst = actTensor (B.Δ a) u.fst + actTensor (B.Δ b) u.fst
            rw [map_add, map_add, LinearMap.add_apply])
        (by change actTensor (B.Δ (a + b)) u.snd + actTensor (B.π (a + b)) u.fst =
              (actTensor (B.Δ a) u.snd + actTensor (B.π a) u.fst) +
              (actTensor (B.Δ b) u.snd + actTensor (B.π b) u.fst)
            rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
            abel)
      zero_smul := fun u => dt_ext
        (by change actTensor (B.Δ 0) u.fst = 0; rw [map_zero, map_zero, LinearMap.zero_apply])
        (by change actTensor (B.Δ 0) u.snd + actTensor (B.π 0) u.fst = 0
            rw [map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
              add_zero]) }

/-- The `H`-linear inclusion `ι : X ⊗_k Y → X[h] ⊗̂ Y[h]` sending `u ↦ (0, u)`. -/
def deformedIncl {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    UndefTensor B X Y →ₗ[H] DeformedTensor B X Y where
  toFun u := ⟨0, u.val⟩
  map_add' u v := by
    change (⟨0, u.val + v.val⟩ : DeformedTensor B X Y) = ⟨0 + 0, u.val + v.val⟩
    simp
  map_smul' a u := by
    change (⟨0, actTensor (B.Δ a) u.val⟩ : DeformedTensor B X Y) =
      ⟨actTensor (B.Δ a) 0, actTensor (B.Δ a) u.val + actTensor (B.π a) 0⟩
    simp

/-- The `H`-linear projection `p : X[h] ⊗̂ Y[h] → X ⊗_k Y` sending `(u, v) ↦ u`. -/
def deformedProj {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    DeformedTensor B X Y →ₗ[H] UndefTensor B X Y where
  toFun u := ⟨u.fst⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `H`-linear nilpotent endomorphism `h : X[h] ⊗̂ Y[h] → X[h] ⊗̂ Y[h]` sending `(u, v) ↦ (0, u)`. -/
def deformedH {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    DeformedTensor B X Y →ₗ[H] DeformedTensor B X Y :=
  (deformedIncl B X Y).comp (deformedProj B X Y)

/-- The symmetric braiding `b : X ⊗_k Y ≃ₗ[H] Y ⊗_k X` on undeformed tensor products. -/
def braidingEquiv {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    UndefTensor B X Y ≃ₗ[H] UndefTensor B Y X := by
  have comm_act : ∀ (p : H ⊗[k] H) (u : X ⊗[k] Y),
      TensorProduct.comm k X Y (actTensor p u) =
        actTensor (TensorProduct.comm k H H p) (TensorProduct.comm k X Y u) := by
    intro p u
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp only [actTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.map_tmul, TensorProduct.comm_tmul]
      | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  exact
    { toFun := fun u => ⟨TensorProduct.comm k X Y u.val⟩
      invFun := fun v => ⟨TensorProduct.comm k Y X v.val⟩
      left_inv := fun u => congrArg UndefTensor.mk ((TensorProduct.comm k X Y).symm_apply_apply u.val)
      right_inv := fun v => congrArg UndefTensor.mk ((TensorProduct.comm k X Y).apply_symm_apply v.val)
      map_add' := fun u v => congrArg UndefTensor.mk (map_add _ u.val v.val)
      map_smul' := fun a u => congrArg UndefTensor.mk (by
        change TensorProduct.comm k X Y (actTensor (B.Δ a) u.val) =
          actTensor (B.Δ a) (TensorProduct.comm k X Y u.val)
        rw [comm_act, B.cocomm]) }

/-- The Baer pullback `{(e₁, e₂) ∈ E(X, Y) × E(Y, X) | b(p₁(e₁)) = p₂(e₂)}` of the two
`H`-module extensions `E(X, Y)` and `b*(E(Y, X))`. -/
def baerPullback {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Submodule H (DeformedTensor B X Y × DeformedTensor B Y X) where
  carrier := {e | braidingEquiv B X Y (deformedProj B X Y e.1) = deformedProj B Y X e.2}
  add_mem' := fun {e₁ e₂} h₁ h₂ => by
    change braidingEquiv B X Y (deformedProj B X Y (e₁.1 + e₂.1)) = deformedProj B Y X (e₁.2 + e₂.2)
    rw [map_add, map_add, map_add, h₁, h₂]
  zero_mem' := by
    change braidingEquiv B X Y (deformedProj B X Y 0) = deformedProj B Y X 0
    simp
  smul_mem' := fun a {e} he => by
    change braidingEquiv B X Y (deformedProj B X Y (a • e.1)) = deformedProj B Y X (a • e.2)
    rw [map_smul, map_smul, map_smul, he]

/-- The anti-diagonal submodule `{(ι₁(w), -ι₂(b(w))) | w ∈ X ⊗_k Y}` quotiented out in the Baer sum. -/
def baerAntiDiag {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] :
    Submodule H (baerPullback B X Y) where
  carrier := {e | ∃ w : UndefTensor B X Y,
    e.1 = (deformedIncl B X Y w, -deformedIncl B Y X (braidingEquiv B X Y w))}
  add_mem' := fun {e₁ e₂} ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ =>
    ⟨w₁ + w₂, by
      change (e₁.1.1 + e₂.1.1, e₁.1.2 + e₂.1.2) = _
      have h11 : e₁.1.1 = deformedIncl B X Y w₁ := congrArg Prod.fst h₁
      have h12 : e₁.1.2 = -deformedIncl B Y X (braidingEquiv B X Y w₁) := congrArg Prod.snd h₁
      have h21 : e₂.1.1 = deformedIncl B X Y w₂ := congrArg Prod.fst h₂
      have h22 : e₂.1.2 = -deformedIncl B Y X (braidingEquiv B X Y w₂) := congrArg Prod.snd h₂
      rw [h11, h12, h21, h22, map_add, map_add, map_add, neg_add]⟩
  zero_mem' := ⟨0, by change (0, 0) = _; simp⟩
  smul_mem' := fun a {e} ⟨w, hw⟩ =>
    ⟨a • w, by
      change (a • e.1.1, a • e.1.2) = _
      have h1 : e.1.1 = deformedIncl B X Y w := congrArg Prod.fst hw
      have h2 : e.1.2 = -deformedIncl B Y X (braidingEquiv B X Y w) := congrArg Prod.snd hw
      rw [h1, h2, map_smul, map_smul, map_smul, smul_neg]⟩

/-- The Baer sum `E(X, Y) + b*(E(Y, X))` representing `ε(X, Y) + ε(Y, X)` in
`Ext¹_H(X ⊗_k Y, X ⊗_k Y)`. -/
abbrev BaerSum {k H : Type} [CommRing k] [Ring H] [Algebra k H]
    (B : CoPoissonBialgebra k H) (X Y : Type)
    [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y] : Type :=
  baerPullback B X Y ⧸ baerAntiDiag B X Y

theorem main :
    ∀ (k H : Type) [CommRing k] [Ring H] [Algebra k H] (B : CoPoissonBialgebra k H)
      (X Y : Type)
      [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
      [AddCommGroup Y] [Module k Y] [Module H Y] [IsScalarTower k H Y],
      ((deformedH B X Y).comp (deformedH B X Y) = 0) ∧
      (Function.Injective (deformedIncl B X Y) ∧
        Function.Surjective (deformedProj B X Y) ∧
        LinearMap.range (deformedIncl B X Y) = LinearMap.ker (deformedProj B X Y) ∧
        ∃ s : UndefTensor B X Y →ₗ[k] DeformedTensor B X Y,
          ∀ u : UndefTensor B X Y, deformedProj B X Y (s u) = u) ∧
      ((∃ s : UndefTensor B X Y →ₗ[H] DeformedTensor B X Y,
          ∀ u : UndefTensor B X Y, deformedProj B X Y (s u) = u) ↔
        ∃ σ : (X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y),
          ∀ (a : H) (u : X ⊗[k] Y),
            actTensor (B.π a) u =
              actTensor (B.Δ a) (σ u) - σ (actTensor (B.Δ a) u)) ∧
      (∃ (pBaer : BaerSum B X Y →ₗ[H] UndefTensor B X Y)
          (sBaer : UndefTensor B X Y →ₗ[H] BaerSum B X Y),
        (∀ e : baerPullback B X Y, pBaer (Submodule.Quotient.mk e) = deformedProj B X Y e.1.1) ∧
        (∀ u : UndefTensor B X Y, pBaer (sBaer u) = u)) := by
  sorry

end OMA.S_mo_87893
