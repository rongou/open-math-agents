import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Finite transitive linear subgroups (mo-335496)

This file formalizes the core mathematical answers to the questions on the
classification of finite transitive linear subgroups of `GL_d(F_q)` (Hering's
classification):

1. **Reading the classification table**:
   - No linear subgroup of `GL_F(V)` acts transitively on all of a nontrivial
     vector space `V` (since every linear automorphism fixes `0`); a transitive
     linear subgroup means one acting transitively on the nonzero vectors
     `V \ {0}`.
   - In the `a = 1` case of the family `SL(a, q) ⊴ G ≤ ΓL(a, q)`, the lower
     bound `SL(1, K)` is indeed trivial (`Subsingleton`), while the real
     constraint is the upper bound `G ≤ ΓL(1, K/F)`.
   - For a finite field extension `K / F` of degree `d ≥ 2`, `ΓL(1, K/F)` has
     order `d * (|K| - 1)` while `GL_F(K)` has order `∏ i : Fin d, (|F|^d - |F|^i)`,
     and `ΓL(1, K/F) = GL_F(K)` holds if and only if `|F| = 2` and `d = 2`;
     in all other cases `ΓL(1, K/F)` is a strictly proper subgroup of `GL_F(K)`.

2. **Structure of `ΓL(1, K/F)`**:
   - `ΓL(1, K/F) ≤ GL_F(K)` is the image of the injective homomorphism from the
     semidirect product `Kˣ ⋊ Gal(K/F)` sending `(u, σ)` to `x ↦ u * σ x`.
   - The multiplicative subgroup `Kˣ` (Singer cycle) acts sharply transitively
     (regularly) on `K \ {0}`, the stabilizer of `1` in `ΓL(1, K/F)` is
     precisely `Gal(K/F)`, and `ΓL(1, K/F)` acts transitively on `K \ {0}`.
   - When `K` is finite, both `Kˣ` and `Gal(K/F)` are cyclic (of orders
     `|K| - 1` and `[K : F]`), and `ΓL(1, K/F)` is solvable of order
     `[K : F] * (|K| - 1)`.

3. **General finite fields `F_{p^n}` versus prime fields `F_p`**:
   - For any field extension `E / F` and `E`-vector space `V`, restriction of
     scalars yields an injective homomorphism `GL_E(V) ↪ GL_F(V)` that preserves
     and reflects transitivity on `V \ {0}`: every transitive linear subgroup
     of `GL_E(V)` already appears as a transitive linear subgroup of `GL_F(V)`.
   - A subgroup `H ≤ GL_F(V)` lies in the image of `GL_E(V)` if and only if
     every element of `H` commutes with scalar multiplication by `E`.
   - For a tower of finite fields `F ≤ E ≤ K`, `ΓL(1, K/E)` embeds into
     `ΓL(1, K/F)` as a subgroup of index `[E : F]`.
-/

namespace OMA.S_mo_335496

/-- The natural action of `Gal(K/F) = (K ≃ₐ[F] K)` on the multiplicative unit
group `Kˣ` by group automorphisms. -/
def unitsAutAction (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (K ≃ₐ[F] K) →* MulAut Kˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := by
    ext u
    rfl
  map_mul' σ τ := by
    ext u
    rfl

/-- The canonical homomorphism from the semidirect product `Kˣ ⋊ Gal(K/F)` into
`GL_F(K) = (K ≃ₗ[F] K)`, sending `(u, σ)` to `x ↦ u * σ x`. -/
def gammaL1Hom (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (Kˣ ⋊[unitsAutAction F K] (K ≃ₐ[F] K)) →* (K ≃ₗ[F] K) where
  toFun p :=
    { toFun := fun x => (p.left : K) * p.right x
      invFun := fun y => p.right.symm ((p.left⁻¹ : Kˣ) * y)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun c x => by
        simp [Algebra.smul_def, mul_left_comm] }
  map_one' := by
    ext x
    simp
  map_mul' p q := by
    ext x
    change ((p.left * (unitsAutAction F K p.right) q.left : Kˣ) : K) *
        (p.right * q.right) x =
      (p.left : K) * p.right ((q.left : K) * q.right x)
    simp [unitsAutAction, mul_assoc]

/-- The 1-dimensional semilinear group `ΓL(1, K/F)` as a subgroup of `GL_F(K)`. -/
def gammaL1 (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Subgroup (K ≃ₗ[F] K) :=
  (gammaL1Hom F K).range

/-- Restriction of scalars from `GL_E(V)` to `GL_F(V)` for a field extension
`E / F` and an `E`-vector space `V`. -/
def restrictScalarsGL (F E V : Type*) [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V] :
    (V ≃ₗ[E] V) →* (V ≃ₗ[F] V) where
  toFun g :=
    { toFun := g
      invFun := g.symm
      left_inv := g.left_inv
      right_inv := g.right_inv
      map_add' := g.map_add
      map_smul' := fun c v => by
        rw [← algebraMap_smul E c v, g.map_smul, algebraMap_smul]
        rfl }
  map_one' := by
    ext v
    rfl
  map_mul' g h := by
    ext v
    rfl

theorem main :
    -- (1a) No linear subgroup acts transitively on all of a nontrivial vector space V.
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]
        (G : Subgroup (V ≃ₗ[F] V)),
        ¬ (∀ u v : V, ∃ g ∈ G, g u = v)) ∧
    -- (1b) For a = 1, SL(1, K) is trivial (Subsingleton).
    (∀ (K : Type*) [Field K],
        Subsingleton (Matrix.SpecialLinearGroup (Fin 1) K)) ∧
    -- (1c) For a finite field extension K / F of degree d ≥ 2, |GL_F(K)| and |ΓL(1, K/F)|
    --      satisfy exact formulas, and ΓL(1, K/F) = GL_F(K) iff |F| = 2 ∧ d = 2.
    (∀ (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K],
        Nat.card (K ≃ₗ[F] K) =
          ∏ i : Fin (Module.finrank F K),
            (Nat.card F ^ Module.finrank F K - Nat.card F ^ (i : ℕ)) ∧
        Nat.card (gammaL1 F K) = Module.finrank F K * (Nat.card K - 1) ∧
        (2 ≤ Module.finrank F K →
          (gammaL1 F K = ⊤ ↔ Nat.card F = 2 ∧ Module.finrank F K = 2))) ∧
    -- (2a) Structure of ΓL(1, K/F) for any field extension K / F:
    --      injective semidirect product embedding, transitivity on K \ {0},
    --      regularity of the Singer subgroup Kˣ, and stabilizer of 1 equals Gal(K/F).
    (∀ (F K : Type*) [Field F] [Field K] [Algebra F K],
        Function.Injective (gammaL1Hom F K) ∧
        (∀ x y : K, x ≠ 0 → y ≠ 0 → ∃ g ∈ gammaL1 F K, g x = y) ∧
        (∀ x y : K, x ≠ 0 → y ≠ 0 →
          ∃! u : Kˣ, gammaL1Hom F K (SemidirectProduct.inl u) x = y) ∧
        (∀ g : K ≃ₗ[F] K,
          (g ∈ gammaL1 F K ∧ g 1 = 1) ↔
            ∃ σ : K ≃ₐ[F] K, g = gammaL1Hom F K (SemidirectProduct.inr σ))) ∧
    -- (2b) For finite K / F, Kˣ and Gal(K/F) are cyclic and ΓL(1, K/F) is solvable.
    (∀ (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K],
        IsCyclic Kˣ ∧ IsCyclic (K ≃ₐ[F] K) ∧ Group.IsSolvable (gammaL1 F K)) ∧
    -- (3a) Restriction of scalars GL_E(V) ↪ GL_F(V) is injective, preserves and
    --      reflects transitivity on V \ {0}, and its image consists of all subgroups
    --      commuting with E-scalar multiplication.
    (∀ (F E V : Type*) [Field F] [Field E] [Algebra F E]
        [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V],
        Function.Injective (restrictScalarsGL F E V) ∧
        (∀ G : Subgroup (V ≃ₗ[E] V),
          (∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g ∈ G, g u = v) ↔
          (∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g ∈ G.map (restrictScalarsGL F E V), g u = v)) ∧
        (∀ H : Subgroup (V ≃ₗ[F] V),
          H ≤ (restrictScalarsGL F E V).range ↔
            ∀ h ∈ H, ∀ (e : E) (v : V), h (e • v) = e • h v)) ∧
    -- (3b) For a finite field tower F ≤ E ≤ K, ΓL(1, K/E) embeds into ΓL(1, K/F)
    --      with index [E : F].
    (∀ (F E K : Type*) [Field F] [Field E] [Field K]
        [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] [Finite K],
        (gammaL1 E K).map (restrictScalarsGL F E K) ≤ gammaL1 F K ∧
        Nat.card (gammaL1 F K) = Module.finrank F E * Nat.card (gammaL1 E K)) := by
  sorry

end OMA.S_mo_335496
