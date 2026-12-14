import Mathlib.Algebra.Lie.Abelian
import Mathlib.Data.Real.Basic

/-!
# Choosing a complementary Lie subalgebra well (MO 356846)

For a compact connected Lie group `G` with Lie algebra `L` (equipped with an
`ad`-invariant inner product) and a codimension-1 closed subgroup `H` with Lie
algebra `H_sub`, we formalize:
1. Any `ad`-invariant orthogonal complement `H_sub^⊥` is 1-dimensional,
   complementary to `H_sub`, and lies in `LieAlgebra.center ℝ L`; consequently
   `H_sub` is automatically a Lie ideal containing `[L, L]`.
2. Every central complementary line `ℝ ∙ w` (`w ∈ center L`, `w ∉ H_sub`) is
   realized as the exact orthogonal complement of `H_sub` for some
   `ad`-invariant inner product on `L`.
3. Inside the central torus `ℝ^m / ℤ^m`, for any nonzero integral covector
   `α : Fin m → ℤ` defining the rational hyperplane `ker α`, the integer
   `vecGcd α` is the minimum positive winding number `∑ α_i u_i`, achieved by
   a primitive integral generator `w : Fin m → ℤ` (`vecGcd w = 1`), giving a
   closed `S^1` subgroup with minimal intersection with `H` (trivial intersection
   when `vecGcd α = 1`).
4. On the Lie algebra `S × (Fin m → ℝ)` of a compact connected Lie group
   (semisimple part `S` plus central torus `ℝ^m`), there exists a primitive
   minimal-winding integral generator `w` and an `ad`-invariant inner product
   whose orthogonal complement to the codimension-1 subalgebra `ker α` is
   precisely `ℝ ∙ (0, w)`.
-/

namespace OMA.S_mo_356846

/-- An `ad`-invariant inner product on a real Lie algebra `L`. -/
structure AdInvariantInnerProduct (L : Type) [LieRing L] [LieAlgebra ℝ L] where
  B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ
  symm : ∀ x y : L, B x y = B y x
  pos_def : ∀ x : L, x ≠ 0 → 0 < B x x
  ad_inv : ∀ x y z : L, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0

/-- The orthogonal complement of a Lie subalgebra `H` with respect to an
`ad`-invariant inner product `I`. -/
def orthComp {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L) : Submodule ℝ L where
  carrier := { v : L | ∀ x ∈ H, I.B x v = 0 }
  add_mem' {u v} hu hv x hx := by
    rw [map_add, hu x hx, hv x hx, add_zero]
  zero_mem' x _ := by
    rw [map_zero]
  smul_mem' c {v} hv x hx := by
    rw [map_smul, smul_eq_mul, hv x hx, mul_zero]

/-- Greatest common divisor of the coordinates of an integer vector `v : Fin m → ℤ`. -/
def vecGcd : {m : ℕ} → (Fin m → ℤ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.gcd (v 0).natAbs (vecGcd (fun i => v i.succ))

/-- Direct product of a real Lie algebra `S` with an abelian central factor `Fin m → ℝ`. -/
structure CompactLieProduct (S : Type) (m : ℕ) where
  semisimple : S
  central : Fin m → ℝ

instance {S : Type} [AddCommGroup S] {m : ℕ} :
    AddCommGroup (CompactLieProduct S m) where
  add x y := ⟨x.semisimple + y.semisimple, x.central + y.central⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.semisimple, -x.central⟩
  sub x y := ⟨x.semisimple - y.semisimple, x.central - y.central⟩
  nsmul n x := ⟨n • x.semisimple, n • x.central⟩
  zsmul n x := ⟨n • x.semisimple, n • x.central⟩
  add_assoc _ _ _ := congrArg₂ CompactLieProduct.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := congrArg₂ CompactLieProduct.mk (zero_add _) (zero_add _)
  add_zero _ := congrArg₂ CompactLieProduct.mk (add_zero _) (add_zero _)
  add_comm _ _ := congrArg₂ CompactLieProduct.mk (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := congrArg₂ CompactLieProduct.mk (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg₂ CompactLieProduct.mk (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg₂ CompactLieProduct.mk (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := congrArg₂ CompactLieProduct.mk (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := congrArg₂ CompactLieProduct.mk (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := congrArg₂ CompactLieProduct.mk
    (SubNegMonoid.zsmul_succ' n a.semisimple) (SubNegMonoid.zsmul_succ' n a.central)
  zsmul_neg' n a := congrArg₂ CompactLieProduct.mk
    (SubNegMonoid.zsmul_neg' n a.semisimple) (SubNegMonoid.zsmul_neg' n a.central)

instance {S : Type} [AddCommGroup S] [Module ℝ S] {m : ℕ} :
    Module ℝ (CompactLieProduct S m) where
  smul c x := ⟨c • x.semisimple, c • x.central⟩
  one_smul _ := congrArg₂ CompactLieProduct.mk (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := congrArg₂ CompactLieProduct.mk (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := congrArg₂ CompactLieProduct.mk (smul_zero _) (smul_zero _)
  smul_add _ _ _ := congrArg₂ CompactLieProduct.mk (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := congrArg₂ CompactLieProduct.mk (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := congrArg₂ CompactLieProduct.mk (zero_smul _ _) (zero_smul _ _)

instance {S : Type} [LieRing S] {m : ℕ} :
    LieRing (CompactLieProduct S m) where
  bracket x y := ⟨⁅x.semisimple, y.semisimple⁆, 0⟩
  add_lie _ _ _ := congrArg₂ CompactLieProduct.mk (add_lie _ _ _) (add_zero 0).symm
  lie_add _ _ _ := congrArg₂ CompactLieProduct.mk (lie_add _ _ _) (add_zero 0).symm
  lie_self _ := congrArg₂ CompactLieProduct.mk (lie_self _) rfl
  leibniz_lie _ _ _ := congrArg₂ CompactLieProduct.mk (leibniz_lie _ _ _) (add_zero 0).symm

instance {S : Type} [LieRing S] [LieAlgebra ℝ S] {m : ℕ} :
    LieAlgebra ℝ (CompactLieProduct S m) where
  lie_smul c _ _ := congrArg₂ CompactLieProduct.mk (lie_smul _ _ _) (smul_zero c).symm

/-- The codimension-1 Lie subalgebra `S × ker(α)` inside `CompactLieProduct S m`. -/
def centralHyperplane (S : Type) [LieRing S] [LieAlgebra ℝ S] {m : ℕ}
    (α : Fin m → ℤ) : LieSubalgebra ℝ (CompactLieProduct S m) where
  carrier := { x | ∑ i : Fin m, (α i : ℝ) * x.central i = 0 }
  add_mem' {x y} hx hy := by
    show ∑ i : Fin m, (α i : ℝ) * (x.central i + y.central i) = 0
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hx, hy, add_zero]
  zero_mem' := by
    show ∑ i : Fin m, (α i : ℝ) * (0 : ℝ) = 0
    simp
  smul_mem' c {x} hx := by
    show ∑ i : Fin m, (α i : ℝ) * (c * x.central i) = 0
    have h1 : ∀ i : Fin m, (α i : ℝ) * (c * x.central i) = c * ((α i : ℝ) * x.central i) :=
      fun i => by ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [hx, mul_zero]
  lie_mem' {x y} _ _ := by
    show ∑ i : Fin m, (α i : ℝ) * (0 : ℝ) = 0
    simp

theorem main :
    (∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
        (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L),
        (∃ φ : L →ₗ[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ = (H : Submodule ℝ L)) →
        IsCompl (H : Submodule ℝ L) (orthComp I H) ∧
        (∃ v ∈ orthComp I H, v ≠ 0 ∧ orthComp I H = Submodule.span ℝ {v}) ∧
        (∀ v ∈ orthComp I H, v ∈ LieAlgebra.center ℝ L) ∧
        (∀ x : L, ∀ h ∈ H, ⁅x, h⁆ ∈ H) ∧
        (∀ x y : L, ⁅x, y⁆ ∈ H)) ∧
    (∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
        (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L),
        (∃ φ : L →ₗ[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ = (H : Submodule ℝ L)) →
        ∀ w : L, w ∈ LieAlgebra.center ℝ L → w ∉ H →
        IsCompl (H : Submodule ℝ L) (Submodule.span ℝ {w}) ∧
        ∃ I' : AdInvariantInnerProduct L, orthComp I' H = Submodule.span ℝ {w}) ∧
    (∀ (m : ℕ) (α : Fin m → ℤ), α ≠ 0 →
        0 < vecGcd α ∧
        (∀ u : Fin m → ℤ, (vecGcd α : ℤ) ∣ ∑ i : Fin m, α i * u i) ∧
        (∃ w : Fin m → ℤ, (∑ i : Fin m, α i * w i = (vecGcd α : ℤ)) ∧ vecGcd w = 1) ∧
        (vecGcd α = 1 → ∀ w : Fin m → ℤ, (∑ i : Fin m, α i * w i = 1) →
          ∀ t : ℝ, (∑ i : Fin m, (α i : ℝ) * (t * (w i : ℝ))) ∈ Set.range (Int.cast : ℤ → ℝ) →
          t ∈ Set.range (Int.cast : ℤ → ℝ))) ∧
    (∀ (S : Type) [LieRing S] [LieAlgebra ℝ S]
        (IS : AdInvariantInnerProduct S) (m : ℕ) (α : Fin m → ℤ), α ≠ 0 →
        ∃ (w : Fin m → ℤ) (I : AdInvariantInnerProduct (CompactLieProduct S m)),
          vecGcd w = 1 ∧
          (∑ i : Fin m, α i * w i = (vecGcd α : ℤ)) ∧
          orthComp I (centralHyperplane S α) =
            Submodule.span ℝ {CompactLieProduct.mk (0 : S) (fun i => (w i : ℝ))}) := by
  sorry

end OMA.S_mo_356846
