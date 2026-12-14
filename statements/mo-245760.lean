import Mathlib

/-!
# Canonical description of $\bigwedge^{n-1} V$ inside $S^+ \otimes S^-$

Source: https://mathoverflow.net/questions/245760

Let $V = \mathbb{C}^{2n}$ ($n \ge 1$) be equipped with the canonical split nondegenerate
symmetric bilinear form $B$ (corresponding to $\mathfrak{so}(2n, \mathbb{C})$ in type $D_n$),
and let $S = S^+ \oplus S^-$ be the Dirac spinor representation of $\mathrm{Cl}(V, Q)$
decomposed into its even and odd half-spin representations of $\mathfrak{so}(2n, \mathbb{C})$.

The spinor-Clifford pairing
`(s₊ ⊗ s₋, x) ↦ spinForm s₊ (cliffAction x s₋)`
is $\mathfrak{so}(2n, \mathbb{C})$-invariant. Restricting $x$ to the canonical Clifford
filtration $\mathcal{F}_{< n-1} \subset \mathrm{Cl}(V, Q)$ spanned by products of fewer than
$n - 1$ vectors of $V$, its left kernel inside $S^+ \otimes S^-$ is an
$\mathfrak{so}(2n, \mathbb{C})$-subrepresentation canonically isomorphic to
$\bigwedge^{n-1} V$ via the degree-$(n-1)$ spinor pairing and the bilinear duality on
$\bigwedge^{n-1} V$. Moreover, on the parity-matched Clifford subspace
$\bigoplus_{k < n,\, k \equiv n-1 \pmod 2} \bigwedge^k V$, the spinor-Clifford pairing
induces an $\mathfrak{so}(2n, \mathbb{C})$-equivariant isomorphism from $S^+ \otimes S^-$
onto the dual of that subspace.
-/

open scoped BigOperators TensorProduct LieAlgebra Matrix

namespace OMA.S_mo_245760

/-- The maximal isotropic subspace $W = \mathbb{C}^n$. -/
abbrev W (n : ℕ) := Fin n → ℂ

/-- The $2n$-dimensional complex orthogonal space $V = W \oplus W^*$. -/
abbrev V (n : ℕ) := (Fin n ⊕ Fin n) → ℂ

/-- The complex orthogonal Lie algebra $\mathfrak{so}(2n, \mathbb{C})$ in type $D_n$. -/
abbrev g (n : ℕ) := LieAlgebra.Orthogonal.typeD (Fin n) ℂ

/-- The canonical split nondegenerate symmetric bilinear form on `V n`. -/
def B (n : ℕ) : V n →ₗ[ℂ] V n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun u v => ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)))
    (fun u₁ u₂ v => by
      simp only [Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun u v₁ v₂ => by
      simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)

/-- The split quadratic form associated with `B n`, satisfying `polar (Q n) = B n`. -/
def Q (n : ℕ) : QuadraticForm ℂ (V n) where
  toFun v := ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)
  toFun_smul a v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exists_companion' := ⟨B n, fun u v => by
    simp only [B, LinearMap.mk₂_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring⟩

/-- Standard Lie module action of `g n` on `V n` by matrix-vector multiplication. -/
instance instLieRingModuleV (n : ℕ) : LieRingModule (g n) (V n) where
  bracket A v := A.1 *ᵥ v
  add_lie A C v := by simp [Matrix.add_mulVec]
  lie_add A u v := by simp [Matrix.mulVec_add]
  leibniz_lie A C v := by
    change A.1 *ᵥ (C.1 *ᵥ v) = (A.1 * C.1 - C.1 * A.1) *ᵥ v + C.1 *ᵥ (A.1 *ᵥ v)
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel

instance instLieModuleV (n : ℕ) : LieModule ℂ (g n) (V n) where
  smul_lie c A v := by simp
  lie_smul c A v := by simp

/-- Auxiliary bilinear map defining the derivation extension of `T : V n →ₗ[ℂ] V n`
to `ExteriorAlgebra ℂ (V n)`. -/
def extDerivAux {n : ℕ} (T : V n →ₗ[ℂ] V n) :
    V n →ₗ[ℂ] ExteriorAlgebra ℂ (V n) × ExteriorAlgebra ℂ (V n) →ₗ[ℂ]
      ExteriorAlgebra ℂ (V n) :=
  LinearMap.mk₂ ℂ
    (fun v p => ExteriorAlgebra.ι ℂ (T v) * p.1 + ExteriorAlgebra.ι ℂ v * p.2)
    (fun v₁ v₂ p => by simp only [map_add, add_mul]; abel)
    (fun c v p => by simp only [map_smul, smul_mul_assoc, smul_add])
    (fun v p₁ p₂ => by simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel)
    (fun c v p => by simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_add])

/-- Unique derivation of `ExteriorAlgebra ℂ (V n)` extending `T : V n →ₗ[ℂ] V n`. -/
def extDeriv {n : ℕ} (T : V n →ₗ[ℂ] V n) :
    ExteriorAlgebra ℂ (V n) →ₗ[ℂ] ExteriorAlgebra ℂ (V n) :=
  CliffordAlgebra.foldr' (0 : QuadraticForm ℂ (V n)) (extDerivAux T)
    (fun v x fx => by
      change ExteriorAlgebra.ι ℂ (T v) * (ExteriorAlgebra.ι ℂ v * x) +
          ExteriorAlgebra.ι ℂ v * (ExteriorAlgebra.ι ℂ (T v) * x + ExteriorAlgebra.ι ℂ v * fx) =
        (0 : QuadraticForm ℂ (V n)) v • fx
      have h1 : ExteriorAlgebra.ι ℂ (T v) * ExteriorAlgebra.ι ℂ v +
          ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ (T v) = 0 := by
        rw [CliffordAlgebra.ι_mul_ι_add_swap]
        simp [QuadraticMap.polar]
      have h2 : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ v = 0 :=
        ExteriorAlgebra.ι_sq_zero v
      calc
        ExteriorAlgebra.ι ℂ (T v) * (ExteriorAlgebra.ι ℂ v * x) +
            ExteriorAlgebra.ι ℂ v *
              (ExteriorAlgebra.ι ℂ (T v) * x + ExteriorAlgebra.ι ℂ v * fx)
          = (ExteriorAlgebra.ι ℂ (T v) * ExteriorAlgebra.ι ℂ v +
              ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ (T v)) * x +
            (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ v) * fx := by noncomm_ring
        _ = 0 * x + 0 * fx := by rw [h1, h2]
        _ = (0 : QuadraticForm ℂ (V n)) v • fx := by simp)
    0

/-- Lie module action of `g n` on `ExteriorAlgebra ℂ (V n)` by derivations. -/
instance instLieRingModuleExterior (n : ℕ) :
    LieRingModule (g n) (ExteriorAlgebra ℂ (V n)) where
  bracket A x := extDeriv (Matrix.toLin' A.1) x
  add_lie A C x := by
    have hfold (T : V n →ₗ[ℂ] V n) (u : V n) (z : ExteriorAlgebra ℂ (V n)) :
        extDeriv T (ExteriorAlgebra.ι ℂ u * z) =
          ExteriorAlgebra.ι ℂ (T u) * z + ExteriorAlgebra.ι ℂ u * extDeriv T z := by
      unfold extDeriv
      rw [CliffordAlgebra.foldr'_ι_mul]
      rfl
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      change extDeriv (Matrix.toLin' (A + C).1) (algebraMap ℂ _ r) =
        extDeriv (Matrix.toLin' A.1) (algebraMap ℂ _ r) +
        extDeriv (Matrix.toLin' C.1) (algebraMap ℂ _ r)
      simp only [extDeriv, CliffordAlgebra.foldr'_algebraMap, smul_zero, add_zero]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]; abel
    | ι_mul y v hx =>
      change extDeriv (Matrix.toLin' (A + C).1) (ExteriorAlgebra.ι ℂ v * y) =
        extDeriv (Matrix.toLin' A.1) (ExteriorAlgebra.ι ℂ v * y) +
        extDeriv (Matrix.toLin' C.1) (ExteriorAlgebra.ι ℂ v * y)
      change extDeriv (Matrix.toLin' (A + C).1) y =
        extDeriv (Matrix.toLin' A.1) y + extDeriv (Matrix.toLin' C.1) y at hx
      rw [hfold, hfold, hfold, hx]
      have hAC : Matrix.toLin' (A + C).1 v = Matrix.toLin' A.1 v + Matrix.toLin' C.1 v := by
        change (A.1 + C.1) *ᵥ v = A.1 *ᵥ v + C.1 *ᵥ v
        rw [Matrix.add_mulVec]
      rw [hAC, map_add, add_mul, mul_add]
      abel
  lie_add A x y := map_add _ x y
  leibniz_lie A C x := by
    have hfold (T : V n →ₗ[ℂ] V n) (u : V n) (z : ExteriorAlgebra ℂ (V n)) :
        extDeriv T (ExteriorAlgebra.ι ℂ u * z) =
          ExteriorAlgebra.ι ℂ (T u) * z + ExteriorAlgebra.ι ℂ u * extDeriv T z := by
      unfold extDeriv
      rw [CliffordAlgebra.foldr'_ι_mul]
      rfl
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      change extDeriv (Matrix.toLin' A.1) (extDeriv (Matrix.toLin' C.1) (algebraMap ℂ _ r)) =
        extDeriv (Matrix.toLin' ⁅A, C⁆.1) (algebraMap ℂ _ r) +
        extDeriv (Matrix.toLin' C.1) (extDeriv (Matrix.toLin' A.1) (algebraMap ℂ _ r))
      simp only [extDeriv, CliffordAlgebra.foldr'_algebraMap, smul_zero, map_zero, add_zero]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]; abel
    | ι_mul y v hx =>
      change extDeriv (Matrix.toLin' A.1) (extDeriv (Matrix.toLin' C.1) (ExteriorAlgebra.ι ℂ v * y)) =
        extDeriv (Matrix.toLin' ⁅A, C⁆.1) (ExteriorAlgebra.ι ℂ v * y) +
        extDeriv (Matrix.toLin' C.1) (extDeriv (Matrix.toLin' A.1) (ExteriorAlgebra.ι ℂ v * y))
      change extDeriv (Matrix.toLin' A.1) (extDeriv (Matrix.toLin' C.1) y) =
        extDeriv (Matrix.toLin' ⁅A, C⁆.1) y +
        extDeriv (Matrix.toLin' C.1) (extDeriv (Matrix.toLin' A.1) y) at hx
      rw [hfold, map_add, hfold, hfold, hfold, hfold, map_add, hfold, hfold]
      have hAC : Matrix.toLin' ⁅A, C⁆.1 v =
          Matrix.toLin' A.1 (Matrix.toLin' C.1 v) - Matrix.toLin' C.1 (Matrix.toLin' A.1 v) := by
        change (A.1 * C.1 - C.1 * A.1) *ᵥ v = A.1 *ᵥ (C.1 *ᵥ v) - C.1 *ᵥ (A.1 *ᵥ v)
        rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hAC, map_sub, sub_mul, hx, mul_add]
      abel

instance instLieModuleExterior (n : ℕ) :
    LieModule ℂ (g n) (ExteriorAlgebra ℂ (V n)) where
  smul_lie c A x := by
    have hfold (T : V n →ₗ[ℂ] V n) (u : V n) (z : ExteriorAlgebra ℂ (V n)) :
        extDeriv T (ExteriorAlgebra.ι ℂ u * z) =
          ExteriorAlgebra.ι ℂ (T u) * z + ExteriorAlgebra.ι ℂ u * extDeriv T z := by
      unfold extDeriv
      rw [CliffordAlgebra.foldr'_ι_mul]
      rfl
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      change extDeriv (Matrix.toLin' (c • A).1) (algebraMap ℂ _ r) =
        c • extDeriv (Matrix.toLin' A.1) (algebraMap ℂ _ r)
      simp only [extDeriv, CliffordAlgebra.foldr'_algebraMap, smul_zero]
    | add x y hx hy =>
      simp only [Bracket.bracket, map_add] at hx hy ⊢
      rw [hx, hy, smul_add]
    | ι_mul y v hx =>
      change extDeriv (Matrix.toLin' (c • A).1) (ExteriorAlgebra.ι ℂ v * y) =
        c • extDeriv (Matrix.toLin' A.1) (ExteriorAlgebra.ι ℂ v * y)
      change extDeriv (Matrix.toLin' (c • A).1) y =
        c • extDeriv (Matrix.toLin' A.1) y at hx
      have hsm : Matrix.toLin' (c • A).1 v = c • Matrix.toLin' A.1 v := by
        change (c • A.1) *ᵥ v = c • (A.1 *ᵥ v)
        rw [Matrix.smul_mulVec]
      rw [hfold, hfold, hsm, map_smul, smul_mul_assoc, hx,
        mul_smul_comm, smul_add]
  lie_smul c A x := map_smul _ c x

/-- The `k`-th exterior power `⋀[ℂ]^k (V n)` as a `g n`-subrepresentation of
`ExteriorAlgebra ℂ (V n)`. -/
def wedgeRep (n k : ℕ) : LieSubmodule ℂ (g n) (ExteriorAlgebra ℂ (V n)) where
  toSubmodule := ⋀[ℂ]^k (V n)
  lie_mem {A x} hx := by
    change extDeriv (Matrix.toLin' A.1) x ∈ ⋀[ℂ]^k (V n)
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simp only [extDeriv, CliffordAlgebra.foldr'_algebraMap, smul_zero, Submodule.zero_mem]
    | add a b j ha hb iha ihb =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihb
    | mem_mul m hm j y hy ihy =>
      obtain ⟨v, rfl⟩ := hm
      have hfold : extDeriv (Matrix.toLin' A.1) (ExteriorAlgebra.ι ℂ v * y) =
          ExteriorAlgebra.ι ℂ (Matrix.toLin' A.1 v) * y +
          ExteriorAlgebra.ι ℂ v * extDeriv (Matrix.toLin' A.1) y := by
        unfold extDeriv
        rw [CliffordAlgebra.foldr'_ι_mul]
        rfl
      change extDeriv (Matrix.toLin' A.1) (ExteriorAlgebra.ι ℂ v * y) ∈
        LinearMap.range (ExteriorAlgebra.ι ℂ) ^ (j + 1)
      rw [hfold, pow_succ']
      exact Submodule.add_mem _
        (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hy)
        (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ihy)

/-- The canonical bilinear duality map `⋀^k V →ₗ[ℂ] (⋀^k V)*` induced by `B n`. -/
noncomputable def wedgeToDual (n k : ℕ) :
    ↥(wedgeRep n k) →ₗ[ℂ] Module.Dual ℂ ↥(wedgeRep n k) :=
  (exteriorPower.pairingDual ℂ (V n) k).comp (exteriorPower.map k (B n))

/-- The Dirac spinor space $S = \bigwedge^\bullet W$. -/
abbrev S (n : ℕ) := ExteriorAlgebra ℂ (W n)

/-- Inner pairing of `y : W n` as a linear functional on `W n`. -/
def dualDot (n : ℕ) : W n →ₗ[ℂ] Module.Dual ℂ (W n) where
  toFun y :=
    { toFun := fun w => ∑ i : Fin n, y i * w i
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  map_add' y₁ y₂ := by ext w; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    apply LinearMap.ext; intro w
    change ∑ i : Fin n, (c * y i) * w i = c * ∑ i : Fin n, y i * w i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Action of a vector `v ∈ V n` on `S n` by wedging on `W` and contracting on `W*`. -/
def cliffVec (n : ℕ) : V n →ₗ[ℂ] Module.End ℂ (S n) where
  toFun v :=
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (fun i => v (Sum.inl i))) +
      CliffordAlgebra.contractLeft (dualDot n (fun i => v (Sum.inr i)))
  map_add' u v := by
    apply LinearMap.ext; intro s
    have h1 : (fun i => (u + v) (Sum.inl i)) =
        (fun i => u (Sum.inl i)) + (fun i => v (Sum.inl i)) := rfl
    have h2 : (fun i => (u + v) (Sum.inr i)) =
        (fun i => u (Sum.inr i)) + (fun i => v (Sum.inr i)) := rfl
    simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, h1, h2, map_add, add_mul]
    abel
  map_smul' c v := by
    apply LinearMap.ext; intro s
    have h1 : (fun i => (c • v) (Sum.inl i)) = c • (fun i => v (Sum.inl i)) := rfl
    have h2 : (fun i => (c • v) (Sum.inr i)) = c • (fun i => v (Sum.inr i)) := rfl
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, h1, h2, map_smul, smul_mul_assoc, smul_add]

/-- The Clifford algebra representation `Cl(V n, Q n) →ₐ[ℂ] End_ℂ(S n)`. -/
def cliffAction (n : ℕ) : CliffordAlgebra (Q n) →ₐ[ℂ] Module.End ℂ (S n) :=
  CliffordAlgebra.lift (Q n)
    ⟨cliffVec n, fun v => by
      apply LinearMap.ext; intro s
      change cliffVec n v (cliffVec n v s) = Q n v • s
      simp only [cliffVec, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.mulLeft_apply]
      rw [mul_add, map_add, CliffordAlgebra.contractLeft_ι_mul,
        ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add,
        CliffordAlgebra.contractLeft_contractLeft, add_zero]
      have hQ : dualDot n (fun i => v (Sum.inr i)) (fun i => v (Sum.inl i)) = Q n v := by
        simp only [dualDot, LinearMap.coe_mk, AddHom.coe_mk, Q]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hQ]
      abel⟩

/-- Standard basis of `V n`. -/
def stdBasis (n : ℕ) (r : Fin n ⊕ Fin n) : V n := Pi.single r 1

/-- Dual basis of `V n` with respect to `B n`. -/
def dualBasis (n : ℕ) (r : Fin n ⊕ Fin n) : V n := Pi.single (Sum.swap r) 1

section SpinLift

local instance (priority := 100) instLocalLieRingClifford {n : ℕ} :
    LieRing (CliffordAlgebra (Q n)) := LieRing.ofAssociativeRing

/-- Explicit embedding of `g n` into `CliffordAlgebra (Q n)` as a Lie algebra homomorphism. -/
noncomputable def spinLift (n : ℕ) : g n →ₗ⁅ℂ⁆ CliffordAlgebra (Q n) where
  toFun A := (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
    CliffordAlgebra.ι (Q n) (A.1 *ᵥ stdBasis n r) *
      CliffordAlgebra.ι (Q n) (dualBasis n r)
  map_add' A C := by
    change (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
        CliffordAlgebra.ι (Q n) ((A.1 + C.1) *ᵥ stdBasis n r) *
          CliffordAlgebra.ι (Q n) (dualBasis n r) = _
    simp only [Matrix.add_mulVec, map_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    change (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
        CliffordAlgebra.ι (Q n) ((c • A.1) *ᵥ stdBasis n r) *
          CliffordAlgebra.ι (Q n) (dualBasis n r) = _
    simp only [Matrix.smul_mulVec, map_smul, smul_mul_assoc,
      ← Finset.smul_sum, RingHom.id_apply, smul_comm c (1 / 2 : ℂ)]
  map_lie' {X Y} := by
    let f : g n → CliffordAlgebra (Q n) := fun A =>
      (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
        CliffordAlgebra.ι (Q n) (A.1 *ᵥ stdBasis n r) *
          CliffordAlgebra.ι (Q n) (dualBasis n r)
    change f ⁅X, Y⁆ = f X * f Y - f Y * f X
    have hBskew (M : g n) (u v : V n) : B n (M.1 *ᵥ u) v = - B n u (M.1 *ᵥ v) := by
      have hM : M.1ᵀ * LieAlgebra.Orthogonal.JD (Fin n) ℂ =
          LieAlgebra.Orthogonal.JD (Fin n) ℂ * (-M.1) :=
        (mem_skewAdjointMatricesSubmodule _ _).mp M.2
      have hBjd (x y : V n) : B n x y = x ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ y) := by
        simp only [B, LinearMap.mk₂_apply, dotProduct, Fintype.sum_sum_type,
          LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
          Matrix.one_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
          Function.comp_apply, Finset.sum_add_distrib]
      rw [hBjd, hBjd]
      calc
        (M.1 *ᵥ u) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v)
          = ((M.1ᵀ)ᵀ *ᵥ u) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v) := by
              rw [Matrix.transpose_transpose]
        _ = (u ᵥ* M.1ᵀ) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v) := by
              rw [Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (M.1ᵀ *ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v)) :=
              (Matrix.dotProduct_mulVec u M.1ᵀ _).symm
        _ = u ⬝ᵥ ((M.1ᵀ * LieAlgebra.Orthogonal.JD (Fin n) ℂ) *ᵥ v) := by
              rw [Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ ((LieAlgebra.Orthogonal.JD (Fin n) ℂ * (-M.1)) *ᵥ v) := by rw [hM]
        _ = - (u ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ (M.1 *ᵥ v))) := by
              rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg]
    have hpolar (u v : V n) : QuadraticMap.polar (Q n) u v = B n u v := by
      change (∑ i : Fin n, (u + v) (Sum.inl i) * (u + v) (Sum.inr i)) -
          (∑ i : Fin n, u (Sum.inl i) * u (Sum.inr i)) -
          (∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)) =
        ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i))
      simp only [Pi.add_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hcomm2 (u v w : V n) :
        CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w -
          CliffordAlgebra.ι (Q n) w * (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v) =
        B n v w • CliffordAlgebra.ι (Q n) u - B n u w • CliffordAlgebra.ι (Q n) v := by
      have h1 : CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w =
          algebraMap ℂ _ (B n v w) -
            CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) v := by
        simpa [hpolar] using CliffordAlgebra.ι_mul_ι_comm (Q := Q n) v w
      have h2 : CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) u =
          algebraMap ℂ _ (B n u w) -
            CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) w :=
        eq_sub_of_add_eq' (by simpa [hpolar] using CliffordAlgebra.ι_mul_ι_add_swap (Q := Q n) u w)
      calc
        CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w -
            CliffordAlgebra.ι (Q n) w * (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v)
          = CliffordAlgebra.ι (Q n) u *
              (CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w) -
            (CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) u) *
              CliffordAlgebra.ι (Q n) v := by simp only [mul_assoc]
        _ = CliffordAlgebra.ι (Q n) u *
              (algebraMap ℂ _ (B n v w) -
                CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) v) -
            (algebraMap ℂ _ (B n u w) -
              CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) w) *
              CliffordAlgebra.ι (Q n) v := by rw [h1, h2]
        _ = algebraMap ℂ _ (B n v w) * CliffordAlgebra.ι (Q n) u -
            algebraMap ℂ _ (B n u w) * CliffordAlgebra.ι (Q n) v := by
          rw [Algebra.commutes (B n v w) (CliffordAlgebra.ι (Q n) u)]
          noncomm_ring
        _ = B n v w • CliffordAlgebra.ι (Q n) u - B n u w • CliffordAlgebra.ι (Q n) v := by
          simp only [Algebra.smul_def]
    have hstd_exp (w : V n) :
        ∑ r : Fin n ⊕ Fin n, B n (dualBasis n r) w • stdBasis n r = w := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, dualBasis,
        Pi.single_apply]
      have hBdual (r : Fin n ⊕ Fin n) : B n (Pi.single (Sum.swap r) 1) w = w r := by
        rcases r with i | i
        · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
        · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
      simp_rw [hBdual]
      simp
    have hdual_exp (w : V n) :
        ∑ r : Fin n ⊕ Fin n, B n (stdBasis n r) w • dualBasis n r = w := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, dualBasis,
        Pi.single_apply]
      have hBstd (r : Fin n ⊕ Fin n) : B n (Pi.single r 1) w = w (Sum.swap r) := by
        rcases r with i | i
        · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
        · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
      simp_rw [hBstd]
      rw [← Equiv.sum_comp (Equiv.sumComm (Fin n) (Fin n))]
      simp only [Sum.swap]
      rcases k with k | k <;> simp
    have hadj (M : g n) (w : V n) :
        f M * CliffordAlgebra.ι (Q n) w - CliffordAlgebra.ι (Q n) w * f M =
        CliffordAlgebra.ι (Q n) (M.1 *ᵥ w) := by
      simp only [f, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      simp_rw [hcomm2]
      rw [Finset.sum_sub_distrib]
      have hterm1 : (∑ r : Fin n ⊕ Fin n,
          B n (dualBasis n r) w • CliffordAlgebra.ι (Q n) (M.1 *ᵥ stdBasis n r)) =
          CliffordAlgebra.ι (Q n) (M.1 *ᵥ w) := by
        conv_rhs => rw [← hstd_exp w]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
      have hterm2 : (∑ r : Fin n ⊕ Fin n,
          B n (M.1 *ᵥ stdBasis n r) w • CliffordAlgebra.ι (Q n) (dualBasis n r)) =
          - CliffordAlgebra.ι (Q n) (M.1 *ᵥ w) := by
        simp_rw [hBskew M, neg_smul, Finset.sum_neg_distrib]
        congr 1
        conv_rhs => rw [← hdual_exp (M.1 *ᵥ w)]
        simp only [map_sum, map_smul]
      rw [hterm1, hterm2, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    have hadj2 (M : g n) (u v : V n) :
        f M * (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v) -
          (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v) * f M =
        CliffordAlgebra.ι (Q n) (M.1 *ᵥ u) * CliffordAlgebra.ι (Q n) v +
          CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) (M.1 *ᵥ v) := by
      calc
        f M * (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v) -
            (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v) * f M
          = (f M * CliffordAlgebra.ι (Q n) u -
              CliffordAlgebra.ι (Q n) u * f M) * CliffordAlgebra.ι (Q n) v +
            CliffordAlgebra.ι (Q n) u * (f M * CliffordAlgebra.ι (Q n) v -
              CliffordAlgebra.ι (Q n) v * f M) := by noncomm_ring
        _ = CliffordAlgebra.ι (Q n) (M.1 *ᵥ u) * CliffordAlgebra.ι (Q n) v +
            CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) (M.1 *ᵥ v) := by
          rw [hadj M u, hadj M v]
    calc
      f ⁅X, Y⁆
        = (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
            (CliffordAlgebra.ι (Q n) (X.1 *ᵥ (Y.1 *ᵥ stdBasis n r)) *
              CliffordAlgebra.ι (Q n) (dualBasis n r) -
            CliffordAlgebra.ι (Q n) (Y.1 *ᵥ (X.1 *ᵥ stdBasis n r)) *
              CliffordAlgebra.ι (Q n) (dualBasis n r)) := by
          simp only [f, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_mulVec,
            Matrix.mulVec_mulVec, map_sub, sub_mul]
      _ = f X * f Y - f Y * f X := by
          have hX : f X * f Y - f Y * f X =
              (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
                (CliffordAlgebra.ι (Q n) (X.1 *ᵥ (Y.1 *ᵥ stdBasis n r)) *
                  CliffordAlgebra.ι (Q n) (dualBasis n r) +
                CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                  CliffordAlgebra.ι (Q n) (X.1 *ᵥ dualBasis n r)) := by
            have hfY : f Y = (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
                CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                  CliffordAlgebra.ι (Q n) (dualBasis n r) := rfl
            calc
              f X * f Y - f Y * f X
                = f X * ((1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
                    CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                      CliffordAlgebra.ι (Q n) (dualBasis n r)) -
                  ((1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
                    CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                      CliffordAlgebra.ι (Q n) (dualBasis n r)) * f X := by rw [← hfY]
              _ = (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
                    (f X * (CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                        CliffordAlgebra.ι (Q n) (dualBasis n r)) -
                      (CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                        CliffordAlgebra.ι (Q n) (dualBasis n r)) * f X) := by
                  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum,
                    Finset.sum_mul, ← Finset.sum_sub_distrib]
              _ = (1 / 2 : ℂ) • ∑ r : Fin n ⊕ Fin n,
                    (CliffordAlgebra.ι (Q n) (X.1 *ᵥ (Y.1 *ᵥ stdBasis n r)) *
                        CliffordAlgebra.ι (Q n) (dualBasis n r) +
                      CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                        CliffordAlgebra.ι (Q n) (X.1 *ᵥ dualBasis n r)) := by
                  congr 1
                  refine Finset.sum_congr rfl fun r _ => ?_
                  exact hadj2 X (Y.1 *ᵥ stdBasis n r) (dualBasis n r)
          rw [hX]
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hswap : (∑ r : Fin n ⊕ Fin n,
              CliffordAlgebra.ι (Q n) (Y.1 *ᵥ stdBasis n r) *
                CliffordAlgebra.ι (Q n) (X.1 *ᵥ dualBasis n r)) =
              - ∑ r : Fin n ⊕ Fin n,
                CliffordAlgebra.ι (Q n) (Y.1 *ᵥ (X.1 *ᵥ stdBasis n r)) *
                  CliffordAlgebra.ι (Q n) (dualBasis n r) := by
            have hcol (r : Fin n ⊕ Fin n) : X.1 *ᵥ dualBasis n r =
                - ∑ s : Fin n ⊕ Fin n,
                  B n (dualBasis n r) (X.1 *ᵥ stdBasis n s) • dualBasis n s := by
              conv_lhs => rw [← hdual_exp (X.1 *ᵥ dualBasis n r)]
              rw [← Finset.sum_neg_distrib]
              simp_rw [← neg_smul]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hsym (u v : V n) : B n u v = B n v u := by
                simp only [B, LinearMap.mk₂_apply]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsym (stdBasis n s) (X.1 *ᵥ dualBasis n r), hBskew X (dualBasis n r) (stdBasis n s)]
            simp_rw [hcol, map_neg, map_sum, map_smul, mul_neg, Finset.mul_sum, mul_smul_comm,
              Finset.sum_neg_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [← smul_mul_assoc]
            rw [← Finset.sum_mul]
            congr 1
            simp_rw [← map_smul]
            rw [← map_sum]
            have hsum_s : (∑ r : Fin n ⊕ Fin n,
                B n (dualBasis n r) (X.1 *ᵥ stdBasis n s) • (Y.1 *ᵥ stdBasis n r)) =
                Y.1 *ᵥ (X.1 *ᵥ stdBasis n s) := by
              conv_rhs => rw [← hstd_exp (X.1 *ᵥ stdBasis n s)]
              simp_rw [← Matrix.mulVec_smul]
              rw [← Matrix.mulVec_sum]
            rw [hsum_s]
          rw [hswap, sub_eq_add_neg]

end SpinLift

/-- Spinor representation of `g n` on `S n` via `cliffAction` and `spinLift`. -/
noncomputable instance instLieRingModuleS (n : ℕ) : LieRingModule (g n) (S n) where
  bracket A s := cliffAction n (spinLift n A) s
  add_lie A C s := by simp only [map_add, LinearMap.add_apply]
  lie_add A s₁ s₂ := map_add _ s₁ s₂
  leibniz_lie A C s := by
    let _ : LieRing (CliffordAlgebra (Q n)) := LieRing.ofAssociativeRing
    change cliffAction n (spinLift n A) (cliffAction n (spinLift n C) s) =
      cliffAction n (spinLift n ⁅A, C⁆) s +
      cliffAction n (spinLift n C) (cliffAction n (spinLift n A) s)
    rw [LieHom.map_lie]
    change cliffAction n (spinLift n A) (cliffAction n (spinLift n C) s) =
      cliffAction n (spinLift n A * spinLift n C - spinLift n C * spinLift n A) s +
      cliffAction n (spinLift n C) (cliffAction n (spinLift n A) s)
    rw [map_sub, map_mul, map_mul]
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    abel

noncomputable instance instLieModuleS (n : ℕ) : LieModule ℂ (g n) (S n) where
  smul_lie c A s := by simp [Bracket.bracket]
  lie_smul c A s := map_smul _ c s

/-- Even/odd half-spin submodule of `S n` preserved by `g n`. -/
noncomputable def halfSpin (n : ℕ) (p : ZMod 2) : LieSubmodule ℂ (g n) (S n) where
  toSubmodule := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p
  lie_mem {A s} hs := by
    change cliffAction n (spinLift n A) s ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) p
    have hvec (v : V n) (i : ZMod 2) {x : S n}
        (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) i) :
        cliffVec n v x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (i + 1) := by
      refine Submodule.add_mem _ ?_ ?_
      · rw [add_comm i 1]
        exact SetLike.mul_mem_graded
          (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ (W n)) _) hx
      · refine CliffordAlgebra.evenOdd_induction (Q := (0 : QuadraticForm ℂ (W n))) i
          (motive := fun z _ =>
            CliffordAlgebra.contractLeft (dualDot n fun i => v (Sum.inr i)) z ∈
              CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) (i + 1))
          ?_ ?_ ?_ x hx
        · intro w hw
          rcases (show i = 0 ∨ i = 1 by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with rfl | rfl
          · have hval : ZMod.val (0 : ZMod 2) = 0 := rfl
            rw [hval, pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hw
            obtain ⟨r, rfl⟩ := hw
            rw [← Algebra.algebraMap_eq_smul_one, CliffordAlgebra.contractLeft_algebraMap]
            exact Submodule.zero_mem _
          · have hval : ZMod.val (1 : ZMod 2) = 1 := rfl
            rw [hval, pow_one] at hw
            obtain ⟨y, rfl⟩ := hw
            change CliffordAlgebra.contractLeft (dualDot n fun i => v (Sum.inr i))
                (ExteriorAlgebra.ι ℂ y) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W n)) 0
            rw [CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ _
              (Submodule.one_le.mp (CliffordAlgebra.one_le_evenOdd_zero _))
        · intro a b ha hb iha ihb
          rw [map_add]
          exact Submodule.add_mem _ iha ihb
        · intro m₁ m₂ z hz ihz
          rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul,
            mul_sub, mul_smul_comm]
          refine Submodule.sub_mem _ ?_ (Submodule.sub_mem _ ?_ ?_)
          · exact Submodule.smul_mem _ _
              (add_comm (1 : ZMod 2) i ▸
                SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₂) hz)
          · exact Submodule.smul_mem _ _
              (add_comm (1 : ZMod 2) i ▸
                SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₁) hz)
          · have hm1 := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₂) ihz
            have hm2 := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ m₁) hm1
            have hidx : (1 : ZMod 2) + (1 + (i + 1)) = i + 1 := by
              rw [← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, zero_add]
            rw [hidx] at hm2
            exact hm2
    simp only [spinLift, LieHom.coe_mk, map_smul, map_sum, map_mul,
      LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
      cliffAction, CliffordAlgebra.lift_ι_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ => ?_)
    have h1 := hvec (dualBasis n r) p hs
    have h2 := hvec (A.1 *ᵥ stdBasis n r) (p + 1) h1
    have hp : p + 1 + 1 = p := by fin_cases p <;> rfl
    rwa [hp] at h2

/-- The positive half-spin representation $S^+ \subset S$. -/
noncomputable abbrev SPlus (n : ℕ) := halfSpin n 0

/-- The negative half-spin representation $S^- \subset S$. -/
noncomputable abbrev SMinus (n : ℕ) := halfSpin n 1

/-- Adjoint action of `g n` on `CliffordAlgebra (Q n)` via `spinLift`. -/
noncomputable instance instLieRingModuleClifford (n : ℕ) :
    LieRingModule (g n) (CliffordAlgebra (Q n)) where
  bracket A x := spinLift n A * x - x * spinLift n A
  add_lie A C x := by simp only [map_add, add_mul, mul_add]; abel
  lie_add A x y := by simp only [mul_add, add_mul]; abel
  leibniz_lie A C x := by
    let _ : LieRing (CliffordAlgebra (Q n)) := LieRing.ofAssociativeRing
    change spinLift n A * (spinLift n C * x - x * spinLift n C) -
        (spinLift n C * x - x * spinLift n C) * spinLift n A =
      (spinLift n ⁅A, C⁆ * x - x * spinLift n ⁅A, C⁆) +
      (spinLift n C * (spinLift n A * x - x * spinLift n A) -
        (spinLift n A * x - x * spinLift n A) * spinLift n C)
    rw [LieHom.map_lie]
    change spinLift n A * (spinLift n C * x - x * spinLift n C) -
        (spinLift n C * x - x * spinLift n C) * spinLift n A =
      ((spinLift n A * spinLift n C - spinLift n C * spinLift n A) * x -
        x * (spinLift n A * spinLift n C - spinLift n C * spinLift n A)) +
      (spinLift n C * (spinLift n A * x - x * spinLift n A) -
        (spinLift n A * x - x * spinLift n A) * spinLift n C)
    noncomm_ring

noncomputable instance instLieModuleClifford (n : ℕ) :
    LieModule ℂ (g n) (CliffordAlgebra (Q n)) where
  smul_lie c A x := by simp only [Bracket.bracket, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  lie_smul c A x := by simp only [Bracket.bracket, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Top-degree determinant functional `⋀^n W → ℂ` extended by zero to other degrees. -/
noncomputable def topCoeff (n : ℕ) : S n →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating fun i =>
    if h : i = n then
      h ▸ (Matrix.detRowAlternating : (W n) [⋀^Fin n]→ₗ[ℂ] ℂ)
    else 0

/-- The canonical `g n`-invariant bilinear spinor form on `S n`. -/
noncomputable def spinForm (n : ℕ) : S n →ₗ[ℂ] S n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun s₁ s₂ => topCoeff n (CliffordAlgebra.reverse s₁ * s₂))
    (fun s₁ s₁' s₂ => by simp only [map_add, add_mul])
    (fun c s₁ s₂ => by simp only [map_smul, smul_mul_assoc])
    (fun s₁ s₂ s₂' => by simp only [mul_add, map_add])
    (fun c s₁ s₂ => by simp only [mul_smul_comm, map_smul])

/-- The canonical spinor-Clifford pairing `(S⁺ ⊗ S⁻) × Cl(V, Q) → ℂ`. -/
noncomputable def spinPairing (n : ℕ) :
    (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) →ₗ[ℂ] CliffordAlgebra (Q n) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun (s₁ : ↥(SPlus n)) (s₂ : ↥(SMinus n)) =>
        { toFun := fun x => spinForm n s₁.1 (cliffAction n x s₂.1)
          map_add' := fun x y => by simp only [map_add, LinearMap.add_apply]
          map_smul' := fun c x => by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] })
      (fun s₁ s₁' s₂ => by
        ext x
        change spinForm n (s₁.1 + s₁'.1) (cliffAction n x s₂.1) =
          spinForm n s₁.1 (cliffAction n x s₂.1) + spinForm n s₁'.1 (cliffAction n x s₂.1)
        simp only [map_add, LinearMap.add_apply])
      (fun c s₁ s₂ => by
        ext x
        change spinForm n (c • s₁.1) (cliffAction n x s₂.1) =
          c * spinForm n s₁.1 (cliffAction n x s₂.1)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun s₁ s₂ s₂' => by
        ext x
        change spinForm n s₁.1 (cliffAction n x (s₂.1 + s₂'.1)) =
          spinForm n s₁.1 (cliffAction n x s₂.1) + spinForm n s₁.1 (cliffAction n x s₂'.1)
        simp only [map_add])
      (fun c s₁ s₂ => by
        ext x
        change spinForm n s₁.1 (cliffAction n x (c • s₂.1)) =
          c * spinForm n s₁.1 (cliffAction n x s₂.1)
        simp only [map_smul, smul_eq_mul]))

/-- Canonical Clifford filtration of products of strictly fewer than `k` vectors in `V n`. -/
def cliffFiltLt (n k : ℕ) : Submodule ℂ (CliffordAlgebra (Q n)) :=
  ⨆ j : {j : ℕ // j < k}, LinearMap.range (CliffordAlgebra.ι (Q n)) ^ (j : ℕ)

/-- Left kernel inside `S⁺ ⊗ S⁻` of the spinor-Clifford pairing restricted to `cliffFiltLt n (n - 1)`. -/
noncomputable def spinKernel (n : ℕ) : Submodule ℂ (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) :=
  ⨅ x : ↥(cliffFiltLt n (n - 1)), LinearMap.ker ((LinearMap.flip (spinPairing n)) x.1)

/-- The image of `⋀^k (V n)` inside `Cl(V n, Q n)` under the Chevalley isomorphism. -/
noncomputable def cliffSub (n k : ℕ) : Submodule ℂ (CliffordAlgebra (Q n)) :=
  Submodule.map (CliffordAlgebra.equivExterior (Q n)).symm.toLinearMap (⋀[ℂ]^k (V n))

/-- The parity-matched Clifford subspace `⨁_{k < n, k ≡ n - 1 [MOD 2]} ⋀^k V` inside `Cl(V n, Q n)`. -/
noncomputable def matchedClifford (n : ℕ) : Submodule ℂ (CliffordAlgebra (Q n)) :=
  ⨆ k : {k : ℕ // k < n ∧ k % 2 = (n - 1) % 2}, cliffSub n k.1

theorem main : ∀ (n : ℕ), 1 ≤ n →
    Function.Bijective (cliffAction n) ∧
    IsCompl (SPlus n).toSubmodule (SMinus n).toSubmodule ∧
    (∀ (A : g n) (s₁ s₂ : S n),
      spinForm n (cliffAction n (spinLift n A) s₁) s₂ +
        spinForm n s₁ (cliffAction n (spinLift n A) s₂) = 0) ∧
    (∀ s₁ : S n, (∀ s₂ : S n, spinForm n s₁ s₂ = 0) → s₁ = 0) ∧
    (∀ (A : g n) (t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) (x : CliffordAlgebra (Q n)),
      spinPairing n ⁅A, t⁆ x + spinPairing n t ⁅A, x⁆ = 0) ∧
    (∀ (A : g n) (x : CliffordAlgebra (Q n)),
      CliffordAlgebra.equivExterior (Q n) ⁅A, x⁆ =
        ⁅A, CliffordAlgebra.equivExterior (Q n) x⁆) ∧
    (∃ K : LieSubmodule ℂ (g n) (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)),
      K.toSubmodule = spinKernel n ∧
      ∃ φ : ↥K ≃ₗ⁅ℂ, g n⁆ ↥(wedgeRep n (n - 1)),
        ∀ (t : ↥K) (ω : ↥(wedgeRep n (n - 1))),
          wedgeToDual n (n - 1) (φ t) ω =
            spinPairing n t.1 ((CliffordAlgebra.equivExterior (Q n)).symm ω.1)) ∧
    (∃ M : LieSubmodule ℂ (g n) (CliffordAlgebra (Q n)),
      M.toSubmodule = matchedClifford n ∧
      ∃ ψ : (↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) ≃ₗ⁅ℂ, g n⁆ Module.Dual ℂ ↥M,
        ∀ (t : ↥(SPlus n) ⊗[ℂ] ↥(SMinus n)) (x : ↥M),
          ψ t x = spinPairing n t x.1) ∧
    (∀ k : ℕ, ∃ C : LieSubmodule ℂ (g n) (CliffordAlgebra (Q n)),
      C.toSubmodule = cliffSub n k ∧
      Nonempty (↥C ≃ₗ⁅ℂ, g n⁆ ↥(wedgeRep n k))) := by
  sorry

end OMA.S_mo_245760
