import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Classical

/-!
# Isometry Groups of Symmetric Spaces (`mo-383908`)

Let `M = G / K` be a Riemannian symmetric space of noncompact type with `G = Isom(M)` and
isotropy `K = Stab_G(o)`, and let `g = k ⊕ p` be the Cartan decomposition of the Lie algebra `g`
associated to a Cartan involution `θ ∈ Aut(g)`.

This file formalizes the answers to the two mathematical questions of MathOverflow 383908:

1. **Question 1 (Automorphisms not preserving `p`)**:
   Every Lie algebra automorphism `φ ∈ Aut(g)` acts on the symmetric space of Cartan involutions
   by conjugation `θ ↦ φ * θ * φ⁻¹` and preserves the canonical Killing-induced Riemannian inner
   product `B_θ(x, y) = -B(x, θ y)`. An automorphism `φ` preserves `p` if and only if it fixes
   the basepoint `θ` (i.e., lies in the isotropy subgroup `K`). In particular, automorphisms
   `φ ∈ Aut(g)` that do *not* preserve `p` still induce genuine isometries of `M` (moving the
   basepoint `o` to `φ · o ≠ o`), as witnessed explicitly on the hyperbolic plane
   `sl(2, K)` with standard Cartan involution `θ(X) = -Xᵀ`.

2. **Question 2 (Connected components of `G` and `Out(g)`)**:
   Whenever the identity component `G° ◁ G` acts transitively on `M = G / K` (so `G = G° · K`),
   the component group `G / G°` is canonically isomorphic to the isotropy component group
   `K / (K ∩ G°)`. For a symmetric space of noncompact type with `G = Aut(g)` and `G° = Int(g)`,
   this identifies `π₀(G) = G / G°` with `Out(g) = Aut(g) / Int(g)`. On `g = sl(2, K)` over any
   Euclidean ordered field `K` (such as `ℝ`), every automorphism is `Ad(g)` for some `g ∈ GL₂(K)`,
   `Int(sl(2, K))` is normal in `Aut(sl(2, K))`, and `Out(sl(2, K)) ≃* ℤˣ` (order 2).
-/

namespace OMA.S_mo_383908

open LieAlgebra.SpecialLinear

/-- The automorphism group `Aut(L)` of a Lie algebra `L` over `R`, with multiplication given
by composition `(f * g)(x) = f(g(x))`. -/
structure LieAut (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] where
  toEquiv : L ≃ₗ⁅R⁆ L

namespace LieAut

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

instance : Group (LieAut R L) where
  mul f g := ⟨g.toEquiv.trans f.toEquiv⟩
  one := ⟨LieEquiv.refl⟩
  inv f := ⟨f.toEquiv.symm⟩
  mul_assoc f g h := by
    apply congrArg LieAut.mk
    ext x
    rfl
  one_mul f := by
    apply congrArg LieAut.mk
    ext x
    rfl
  mul_one f := by
    apply congrArg LieAut.mk
    ext x
    rfl
  inv_mul_cancel f := by
    apply congrArg LieAut.mk
    ext x
    exact f.toEquiv.symm_apply_apply x

end LieAut

/-- A Cartan involution of a Lie algebra `L` over a linearly ordered field `K`: an involutive
automorphism `θ ∈ Aut(L)` whose twisted Killing form `B_θ(x, y) = -B(x, θ y)` is positive
definite. -/
def IsCartanInvolution (K L : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LieRing L] [LieAlgebra K L] (θ : LieAut K L) : Prop :=
  θ * θ = 1 ∧ ∀ x : L, x ≠ 0 → 0 < -killingForm K L x (θ.toEquiv x)

/-- The Killing-induced Riemannian bilinear form `B_θ(x, y) = -B(x, θ y)` attached to a
Cartan involution `θ`. -/
noncomputable def cartanMetric (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (θ : LieAut K L) (x y : L) : K :=
  -killingForm K L x (θ.toEquiv y)

/-- The `-1`-eigenspace `p_θ = {x ∈ L | θ(x) = -x}` of a Cartan involution `θ`, identified
with the tangent space `T_θ M` of the symmetric space of Cartan involutions. -/
def cartanP (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (θ : LieAut K L) : Set L :=
  {x : L | θ.toEquiv x = -x}

/-- The standard Cartan involution `X ↦ -Xᵀ` on `sl(2, K)`. -/
def sl2CartanTheta (K : Type*) [Field K] : LieAut K (sl (Fin 2) K) where
  toEquiv :=
    { toFun := fun X => ⟨-X.1.transpose, by
        change (-X.1.transpose).trace = 0
        have htr : X.1.trace = 0 := X.2; rw [Matrix.trace_neg, Matrix.trace_transpose, htr, neg_zero]⟩
      invFun := fun X => ⟨-X.1.transpose, by
        change (-X.1.transpose).trace = 0
        have htr : X.1.trace = 0 := X.2; rw [Matrix.trace_neg, Matrix.trace_transpose, htr, neg_zero]⟩
      left_inv := fun X => by
        apply Subtype.ext
        change -(-X.1.transpose).transpose = X.1
        simp
      right_inv := fun X => by
        apply Subtype.ext
        change -(-X.1.transpose).transpose = X.1
        simp
      map_add' := fun X Y => by
        apply Subtype.ext
        change -(X.1 + Y.1).transpose = -X.1.transpose + -Y.1.transpose
        rw [Matrix.transpose_add, neg_add]
      map_smul' := fun c X => by
        apply Subtype.ext
        change -(c • X.1).transpose = c • (-X.1.transpose)
        rw [Matrix.transpose_smul, smul_neg]
      map_lie' := fun {X Y} => by
        apply Subtype.ext
        change -(X.1 * Y.1 - Y.1 * X.1).transpose =
          (-X.1.transpose) * (-Y.1.transpose) - (-Y.1.transpose) * (-X.1.transpose)
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          neg_sub, neg_mul_neg, neg_mul_neg] }

/-- Adjoint conjugation `Ad(g) : X ↦ g X g⁻¹` on `sl(2, K)` for an invertible `2 × 2` matrix
`g ∈ GL₂(K)`. -/
noncomputable def sl2Ad (K : Type*) [Field K] (g : Matrix (Fin 2) (Fin 2) K)
    (hg : g.det ≠ 0) : LieAut K (sl (Fin 2) K) where
  toEquiv :=
    { toFun := fun X =>
        ⟨g * X.1 * g⁻¹, by
          have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
          calc (g * X.1 * g⁻¹).trace
              = (g⁻¹ * (g * X.1)).trace := Matrix.trace_mul_comm (g * X.1) g⁻¹
            _ = ((g⁻¹ * g) * X.1).trace := by rw [Matrix.mul_assoc]
            _ = X.1.trace := by rw [Matrix.nonsing_inv_mul g hunit, Matrix.one_mul]
            _ = 0 := X.2⟩
      invFun := fun X =>
        ⟨g⁻¹ * X.1 * g, by
          have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
          calc (g⁻¹ * X.1 * g).trace
              = (g * (g⁻¹ * X.1)).trace := Matrix.trace_mul_comm (g⁻¹ * X.1) g
            _ = ((g * g⁻¹) * X.1).trace := by rw [Matrix.mul_assoc]
            _ = X.1.trace := by rw [Matrix.mul_nonsing_inv g hunit, Matrix.one_mul]
            _ = 0 := X.2⟩
      left_inv := fun X => by
        have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
        apply Subtype.ext
        change g⁻¹ * (g * X.1 * g⁻¹) * g = X.1
        calc g⁻¹ * (g * X.1 * g⁻¹) * g
            = (g⁻¹ * g) * X.1 * (g⁻¹ * g) := by simp [Matrix.mul_assoc]
          _ = X.1 := by rw [Matrix.nonsing_inv_mul g hunit, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun X => by
        have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
        apply Subtype.ext
        change g * (g⁻¹ * X.1 * g) * g⁻¹ = X.1
        calc g * (g⁻¹ * X.1 * g) * g⁻¹
            = (g * g⁻¹) * X.1 * (g * g⁻¹) := by simp [Matrix.mul_assoc]
          _ = X.1 := by rw [Matrix.mul_nonsing_inv g hunit, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun X Y => by
        apply Subtype.ext
        change g * (X.1 + Y.1) * g⁻¹ = g * X.1 * g⁻¹ + g * Y.1 * g⁻¹
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        apply Subtype.ext
        change g * (c • X.1) * g⁻¹ = c • (g * X.1 * g⁻¹)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      map_lie' := fun {X Y} => by
        have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
        apply Subtype.ext
        change g * (X.1 * Y.1 - Y.1 * X.1) * g⁻¹ =
          (g * X.1 * g⁻¹) * (g * Y.1 * g⁻¹) - (g * Y.1 * g⁻¹) * (g * X.1 * g⁻¹)
        have h1 : (g * X.1 * g⁻¹) * (g * Y.1 * g⁻¹) = g * (X.1 * Y.1) * g⁻¹ := by
          calc (g * X.1 * g⁻¹) * (g * Y.1 * g⁻¹)
              = g * X.1 * ((g⁻¹ * g) * Y.1) * g⁻¹ := by simp [Matrix.mul_assoc]
            _ = g * (X.1 * Y.1) * g⁻¹ := by
                rw [Matrix.nonsing_inv_mul g hunit, Matrix.one_mul]
                simp only [Matrix.mul_assoc]
        have h2 : (g * Y.1 * g⁻¹) * (g * X.1 * g⁻¹) = g * (Y.1 * X.1) * g⁻¹ := by
          calc (g * Y.1 * g⁻¹) * (g * X.1 * g⁻¹)
              = g * Y.1 * ((g⁻¹ * g) * X.1) * g⁻¹ := by simp [Matrix.mul_assoc]
            _ = g * (Y.1 * X.1) * g⁻¹ := by
                rw [Matrix.nonsing_inv_mul g hunit, Matrix.one_mul]
                simp only [Matrix.mul_assoc]
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul] }

/-- The inner automorphism subgroup `Int(sl(2, K)) = Ad(SL₂(K)) ≤ Aut(sl(2, K))`. -/
noncomputable def sl2InnerAut (K : Type*) [Field K] : Subgroup (LieAut K (sl (Fin 2) K)) where
  carrier := {φ | ∃ (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det = 1),
    φ = sl2Ad K g (by rw [hg]; exact one_ne_zero)}
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁ * g₂, by simp [Matrix.det_mul, hg₁, hg₂], ?_⟩
    apply congrArg LieAut.mk
    ext X : 1
    apply Subtype.ext
    change g₁ * (g₂ * X.1 * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂) * X.1 * (g₁ * g₂)⁻¹
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  one_mem' := by
    refine ⟨1, Matrix.det_one, ?_⟩
    apply congrArg LieAut.mk
    ext X : 1
    apply Subtype.ext
    change X.1 = (1 : Matrix (Fin 2) (Fin 2) K) * X.1 * (1 : Matrix (Fin 2) (Fin 2) K)⁻¹
    simp
  inv_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    have hg_inv : g⁻¹.det = 1 := by simp [Matrix.det_nonsing_inv, hg]
    refine ⟨g⁻¹, hg_inv, ?_⟩
    have hu : IsUnit g.det := by rw [hg]; exact isUnit_one
    apply congrArg LieAut.mk
    ext X : 1
    apply Subtype.ext
    change g⁻¹ * X.1 * g = g⁻¹ * X.1 * (g⁻¹)⁻¹
    rw [Matrix.nonsing_inv_nonsing_inv g hu]

theorem main :
    -- Part 1 (Question 1, general): every `φ ∈ Aut(L)` acts on Cartan involutions as a
    -- Killing-metric isometry, and preserving `p_θ` characterizes the isotropy `Stab(θ)`.
    (∀ {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        [LieRing L] [LieAlgebra K L]
        (θ φ : LieAut K L),
        IsCartanInvolution K L θ →
        IsCartanInvolution K L (φ * θ * φ⁻¹) ∧
        (∀ x y : L,
          cartanMetric K L (φ * θ * φ⁻¹) (φ.toEquiv x) (φ.toEquiv y) =
            cartanMetric K L θ x y) ∧
        ((∀ x : L, x ∈ cartanP K L θ ↔ φ.toEquiv x ∈ cartanP K L θ) ↔
          φ * θ * φ⁻¹ = θ)) ∧
    -- Part 2 (Question 1, explicit witness on `sl(2, K)`): `θ(X) = -Xᵀ` is a Cartan
    -- involution, and there exists `φ ∈ Aut(sl(2, K))` that does NOT preserve `p_θ` yet
    -- induces a Killing-metric isometry moving `θ` to `φ * θ * φ⁻¹ ≠ θ`.
    (∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        IsCartanInvolution K (sl (Fin 2) K) (sl2CartanTheta K) ∧
        ∃ φ : LieAut K (sl (Fin 2) K),
          (∃ x ∈ cartanP K (sl (Fin 2) K) (sl2CartanTheta K),
            φ.toEquiv x ∉ cartanP K (sl (Fin 2) K) (sl2CartanTheta K)) ∧
          IsCartanInvolution K (sl (Fin 2) K) (φ * sl2CartanTheta K * φ⁻¹) ∧
          (∀ x y : sl (Fin 2) K,
            cartanMetric K (sl (Fin 2) K) (φ * sl2CartanTheta K * φ⁻¹)
              (φ.toEquiv x) (φ.toEquiv y) =
            cartanMetric K (sl (Fin 2) K) (sl2CartanTheta K) x y)) ∧
    -- Part 3 (Question 2, general): whenever `G° ◁ G` satisfies `G = G° · K` (transitive
    -- action of the identity component on `M = G / K`), `K / (K ∩ G°) ≃* G / G°`.
    (∀ {G : Type} [Group G] (G0 : Subgroup G) [G0.Normal] (K_sub : Subgroup G),
        (∀ g : G, ∃ g0 ∈ G0, ∃ k ∈ K_sub, g = g0 * k) →
        Nonempty ((K_sub ⧸ (G0.subgroupOf K_sub)) ≃* (G ⧸ G0))) ∧
    -- Part 4 (Question 2, explicit computation on `sl(2, K)` over any Euclidean ordered
    -- field `K`, e.g. `ℝ`): `Int(sl(2, K))` is normal in `Aut(sl(2, K))`, every automorphism
    -- is `Ad(g)` for some `g ∈ GL₂(K)`, and `Out(sl(2, K)) = Aut / Int ≃* ℤˣ`.
    (∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        (∀ r : K, 0 < r → ∃ s : K, s * s = r) →
        ∃ hnorm : (sl2InnerAut K).Normal,
          (∀ φ : LieAut K (sl (Fin 2) K),
            ∃ (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0), φ = sl2Ad K g hg) ∧
          (letI := hnorm
           Nonempty ((LieAut K (sl (Fin 2) K) ⧸ sl2InnerAut K) ≃* ℤˣ))) := by
  sorry

end OMA.S_mo_383908
