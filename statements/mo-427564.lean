import Mathlib.Topology.UnitInterval
import Mathlib.Data.Finsupp.SMul

/-!
# Singular homology using singular cubes (mo-427564)

Formalization of the unnormalized vs. normalized cubical singular chain complex:
1. `∂² = 0` holds for the unnormalized cubical boundary operator on any topological space.
2. On a point (`PUnit`), every unnormalized boundary map is `0`, so the `n`-th unnormalized
   cubical homology is isomorphic to `ℤ` in every degree `n : ℕ` (violating the dimension axiom).
3. Quotienting by the degenerate cubical subgroup `DegenerateSubgroup X n` preserves the
   boundary operator and restores the dimension axiom on `PUnit` (`DegenerateSubgroup PUnit n = ⊤`
   for `n ≥ 1`, and `⊥` for `n = 0`).
4. The homotopy axiom (`∂ ∘ h + h ∘ ∂ = f_# - g_#`), functoriality, and relative short exact
   sequences for pairs `(X, A)` continue to hold in the unnormalized cubical complex.
5. The last-coordinate degeneracy operator `sLast` is a degree-`+1` chain map with a left inverse,
   explaining the suspension shifts `⨁_{k ≥ 0} Σ^k Hℤ` of the unnormalized homology theory.
-/

namespace OMA.S_mo_427564

/-- A singular `n`-cube in a topological space `X` is a continuous map `(Fin n → I) → X`. -/
abbrev SingularCube (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  { f : (Fin n → unitInterval) → X // Continuous f }

/-- The unnormalized cubical `n`-chain group of `X` with `ℤ` coefficients. -/
abbrev CubicalChain (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  SingularCube X n →₀ ℤ

/-- Insert a coordinate `b : unitInterval` at position `i : Fin (n + 1)` into `t : Fin n → unitInterval`. -/
def insertCoord {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (t : Fin n → unitInterval) : Fin (n + 1) → unitInterval :=
  fun j =>
    if _ : j = i then b
    else if h : j.1 < i.1 then t ⟨j.1, by omega⟩
    else t ⟨j.1 - 1, by
      have hj : j.1 ≠ i.1 := fun heq => ‹j ≠ i› (Fin.ext heq)
      omega⟩

/-- The `i`-th `b`-face (`b ∈ I`, typically `0` or `1`) of a singular `(n+1)`-cube. -/
noncomputable def faceCube {X : Type*} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) (b : unitInterval) (σ : SingularCube X (n + 1)) : SingularCube X n :=
  ⟨fun t => σ.1 (insertCoord i b t),
    σ.2.comp (continuous_pi fun j => by
      dsimp [insertCoord]
      split_ifs
      · exact continuous_const
      · exact continuous_apply _
      · exact continuous_apply _)⟩

/-- The cubical boundary homomorphism `∂ : C_{n+1}^□(X) →+ C_n^□(X)`. -/
noncomputable def cubicalBoundary {X : Type*} [TopologicalSpace X] {n : ℕ} :
    CubicalChain X (n + 1) →+ CubicalChain X n where
  toFun c := c.sum fun σ k =>
    k • ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      (Finsupp.single (faceCube i 0 σ) (1 : ℤ) - Finsupp.single (faceCube i 1 σ) (1 : ℤ))
  map_zero' := by simp
  map_add' a b := by
    classical
    rw [Finsupp.sum_add_index]
    · intro _ _; simp
    · intro _ _ _ _; rw [add_smul]

/-- A singular `n`-cube is degenerate if it is independent of at least one coordinate. -/
def IsDegenerate {X : Type*} [TopologicalSpace X] {n : ℕ} (σ : SingularCube X n) : Prop :=
  ∃ i : Fin n, ∀ t s : Fin n → unitInterval, (∀ j ≠ i, t j = s j) → σ.1 t = σ.1 s

/-- The subgroup of degenerate cubical `n`-chains. -/
noncomputable def DegenerateSubgroup (X : Type*) [TopologicalSpace X] (n : ℕ) :
    AddSubgroup (CubicalChain X n) :=
  AddSubgroup.closure { c | ∃ σ : SingularCube X n, IsDegenerate σ ∧ c = Finsupp.single σ (1 : ℤ) }

/-- Functoriality: a continuous map `f : C(X, Y)` induces a chain map on cubical chains. -/
noncomputable def cubicalMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) {n : ℕ} : CubicalChain X n →+ CubicalChain Y n where
  toFun c := c.sum fun σ k => Finsupp.single ⟨f ∘ σ.1, f.continuous.comp σ.2⟩ k
  map_zero' := by simp
  map_add' a b := by
    classical
    rw [Finsupp.sum_add_index]
    · intro _ _; simp
    · intro _ _ _ _; simp [Finsupp.single_add]

/-- The prism chain homotopy operator `C_n^□(X) →+ C_{n+1}^□(Y)` associated to a homotopy `H`. -/
noncomputable def cubicalPrism {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : ContinuousMap (unitInterval × X) Y) {n : ℕ} :
    CubicalChain X n →+ CubicalChain Y (n + 1) where
  toFun c := c.sum fun σ k =>
    Finsupp.single
      ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
        H.continuous.comp
          ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩
      k
  map_zero' := by simp
  map_add' a b := by
    classical
    rw [Finsupp.sum_add_index]
    · intro _ _; simp
    · intro _ _ _ _; simp [Finsupp.single_add]

/-- Inserting a constant coordinate at the last position `Fin.last n`. -/
noncomputable def sLast {X : Type*} [TopologicalSpace X] {n : ℕ} :
    CubicalChain X n →+ CubicalChain X (n + 1) where
  toFun c := c.sum fun σ k =>
    Finsupp.single
      ⟨fun t => σ.1 (t ∘ Fin.castSucc),
        σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩
      k
  map_zero' := by simp
  map_add' a b := by
    classical
    rw [Finsupp.sum_add_index]
    · intro _ _; simp
    · intro _ _ _ _; simp [Finsupp.single_add]

theorem main :
    (∀ (X : Type*) [TopologicalSpace X] (n : ℕ) (c : CubicalChain X (n + 2)),
      cubicalBoundary (cubicalBoundary c) = 0) ∧
    (∀ (n : ℕ),
      (∀ c : CubicalChain PUnit (n + 1), cubicalBoundary c = 0) ∧
      Nonempty (CubicalChain PUnit n ≃+ ℤ)) ∧
    ((∀ (X : Type*) [TopologicalSpace X] (n : ℕ) (c : CubicalChain X (n + 1)),
      c ∈ DegenerateSubgroup X (n + 1) → cubicalBoundary c ∈ DegenerateSubgroup X n) ∧
      (∀ n : ℕ, DegenerateSubgroup PUnit (n + 1) = ⊤) ∧
      DegenerateSubgroup PUnit 0 = ⊥) ∧
    ((∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
        (f : ContinuousMap X Y) (n : ℕ) (c : CubicalChain X (n + 1)),
        cubicalBoundary (cubicalMap f c) = cubicalMap f (cubicalBoundary c)) ∧
      (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
        (H : ContinuousMap (unitInterval × X) Y),
        let f0 : ContinuousMap X Y := ⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        let f1 : ContinuousMap X Y := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (∀ c : CubicalChain X 0, cubicalBoundary (cubicalPrism H c) = cubicalMap f0 c - cubicalMap f1 c) ∧
        (∀ (n : ℕ) (c : CubicalChain X (n + 1)),
          cubicalBoundary (cubicalPrism H c) + cubicalPrism H (cubicalBoundary c) =
            cubicalMap f0 c - cubicalMap f1 c)) ∧
      (∀ (X : Type*) [TopologicalSpace X] (A : Set X) (n : ℕ),
        Function.Injective (cubicalMap (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap A X) (n := n)))) ∧
    ((∀ (X : Type*) [TopologicalSpace X] (c : CubicalChain X 0),
        cubicalBoundary (sLast c) = 0) ∧
      (∀ (X : Type*) [TopologicalSpace X] (n : ℕ) (c : CubicalChain X (n + 1)),
        cubicalBoundary (sLast c) = sLast (cubicalBoundary c)) ∧
      (∀ (X : Type*) [TopologicalSpace X] (n : ℕ),
        Function.Injective (sLast (X := X) (n := n)))) := by
  sorry

end OMA.S_mo_427564
