import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Topology.Algebra.Group.Basic

namespace OMA.S_mo_358098

/-- The conjugacy equivalence relation on a group `G`: `x ~ y` iff `∃ g, g * x * g⁻¹ = y`. -/
def conjSetoid (G : Type*) [Group G] : Setoid G where
  r x y := ∃ g : G, g * x * g⁻¹ = y
  iseqv :=
    ⟨fun x => ⟨1, by simp⟩,
     fun {x y} ⟨g, h⟩ => ⟨g⁻¹, by rw [← h]; group⟩,
     fun {x y z} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by rw [← h₂, ← h₁]; group⟩⟩

/-- A map `φ : G → H` between groups preserves conjugacy classes. -/
def IsConjPreserving {G H : Type*} [Group G] [Group H] (φ : G → H) : Prop :=
  ∀ g x : G, ∃ h : H, h * φ x * h⁻¹ = φ (g * x * g⁻¹)

/-- The commutative unital `⋆`-subalgebra of continuous class functions on a group `G`. -/
def classFunctionSubalgebra (G : Type*) [TopologicalSpace G] [Group G] :
    StarSubalgebra ℂ C(G, ℂ) where
  carrier := { f : C(G, ℂ) | ∀ x y : G, f (x * y) = f (y * x) }
  mul_mem' {f g} hf hg x y := by
    change f (x * y) * g (x * y) = f (y * x) * g (y * x)
    rw [hf x y, hg x y]
  one_mem' _ _ := rfl
  add_mem' {f g} hf hg x y := by
    change f (x * y) + g (x * y) = f (y * x) + g (y * x)
    rw [hf x y, hg x y]
  zero_mem' _ _ := rfl
  algebraMap_mem' _ _ _ := rfl
  star_mem' {f} hf x y := by
    change star (f (x * y)) = star (f (y * x))
    rw [hf x y]

/-- The classical coproduct `Δ_G : C(G, ℂ) →⋆ₐ[ℂ] C(G × G, ℂ)`, `(Δ_G f)(x, y) = f (x * y)`. -/
noncomputable def classicalCoprod (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] :
    C(G, ℂ) →⋆ₐ[ℂ] C(G × G, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨fun p : G × G => p.1 * p.2, continuous_mul⟩

/-- The classical tensor flip `σ_G : C(G × G, ℂ) →⋆ₐ[ℂ] C(G × G, ℂ)`, `(σ_G F)(x, y) = F (y, x)`. -/
noncomputable def classicalFlip (G : Type*) [TopologicalSpace G] :
    C(G × G, ℂ) →⋆ₐ[ℂ] C(G × G, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨Prod.swap, continuous_swap⟩

/-- The quantum conjugacy-class subalgebra (cocommutative locus) `{a ∈ A | Δ a = σ (Δ a)}`
    associated to a unital `C⋆`-algebra `A` with coproduct `Δ : A →⋆ₐ[ℂ] A₂` and flip
    `σ : A₂ →⋆ₐ[ℂ] A₂`. -/
def cocommSubalgebra {A A₂ : Type*} [CStarAlgebra A] [CStarAlgebra A₂]
    (Δ : A →⋆ₐ[ℂ] A₂) (σ : A₂ →⋆ₐ[ℂ] A₂) : StarSubalgebra ℂ A where
  carrier := { a : A | Δ a = σ (Δ a) }
  mul_mem' {a b} ha hb := by
    change Δ (a * b) = σ (Δ (a * b))
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) ha hb
  one_mem' := by
    change Δ 1 = σ (Δ 1)
    rw [map_one, map_one]
  add_mem' {a b} ha hb := by
    change Δ (a + b) = σ (Δ (a + b))
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ha hb
  zero_mem' := by
    change Δ 0 = σ (Δ 0)
    rw [map_zero, map_zero]
  algebraMap_mem' c := by
    change Δ (algebraMap ℂ A c) = σ (Δ (algebraMap ℂ A c))
    rw [AlgHomClass.commutes, AlgHomClass.commutes]
  star_mem' {a} ha := by
    change Δ (star a) = σ (Δ (star a))
    rw [map_star, map_star]
    exact congrArg star ha

/-- Complete characterization of the maximal category of compact Hausdorff topological groups
    on which `G ↦ C(G̃, ℂ)` is a functor to unital `C⋆`-algebras, and its natural maximal
    extension `A ↦ A_cocomm` to compact quantum groups (unital `C⋆`-algebras with coproduct). -/
theorem main :
    -- Part 1: For every compact Hausdorff topological group `G`, the conjugacy-class quotient
    -- `G̃ = Quotient (conjSetoid G)` is compact Hausdorff, the quotient map is open, and pullback
    -- gives an isometric unital `⋆`-isomorphism `C(G̃, ℂ) ≃⋆ₐ[ℂ] classFunctionSubalgebra G`.
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G],
      CompactSpace (Quotient (conjSetoid G)) ∧
      T2Space (Quotient (conjSetoid G)) ∧
      IsOpenMap (Quotient.mk (conjSetoid G)) ∧
      ∃ e : C(Quotient (conjSetoid G), ℂ) ≃⋆ₐ[ℂ] classFunctionSubalgebra G,
        (∀ f : C(Quotient (conjSetoid G), ℂ), ∀ x : G,
          (e f : C(G, ℂ)) x = f (Quotient.mk (conjSetoid G) x)) ∧
        (∀ f : C(Quotient (conjSetoid G), ℂ), ‖(e f : C(G, ℂ))‖ = ‖f‖)) ∧
    -- Part 2: Maximal category `TG` of compact Hausdorff groups for `F(G) = C(G̃, ℂ)`:
    -- (a) A continuous map `φ : C(G, H)` induces a pullback `⋆`-homomorphism
    --     `C(H̃, ℂ) →⋆ₐ[ℂ] C(G̃, ℂ)` iff `φ` is conjugacy-preserving;
    -- (b) Conjugacy-preserving continuous maps contain all continuous group homomorphisms and
    --     anti-homomorphisms, are closed under identity and composition, and `F` is a unique
    --     contravariant functor on this maximal category.
    (∀ (G H : Type) [TopologicalSpace G] [Group G]
        [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
        [CompactSpace H] [T2Space H],
      (∀ φ : C(G, H),
        (∃ ψ : C(Quotient (conjSetoid H), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ),
          ∀ f : C(Quotient (conjSetoid H), ℂ), ∀ x : G,
            ψ f (Quotient.mk (conjSetoid G) x) = f (Quotient.mk (conjSetoid H) (φ x))) ↔
        IsConjPreserving φ) ∧
      (∀ φ : C(G, H),
        ((∀ x y : G, φ (x * y) = φ x * φ y) ∨ (∀ x y : G, φ (x * y) = φ y * φ x)) →
        IsConjPreserving φ) ∧
      (∀ (K : Type) [TopologicalSpace K] [Group K]
          (φ₁ : C(G, H)) (φ₂ : C(H, K)),
        IsConjPreserving φ₁ → IsConjPreserving φ₂ →
        IsConjPreserving (φ₂.comp φ₁) ∧
        ∀ (ψ₁ : C(Quotient (conjSetoid H), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ))
          (ψ₂ : C(Quotient (conjSetoid K), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid H), ℂ))
          (ψ₁₂ : C(Quotient (conjSetoid K), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ)),
          (∀ f x, ψ₁ f (Quotient.mk (conjSetoid G) x) = f (Quotient.mk (conjSetoid H) (φ₁ x))) →
          (∀ f y, ψ₂ f (Quotient.mk (conjSetoid H) y) = f (Quotient.mk (conjSetoid K) (φ₂ y))) →
          (∀ f x, ψ₁₂ f (Quotient.mk (conjSetoid G) x) =
            f (Quotient.mk (conjSetoid K) (φ₂ (φ₁ x)))) →
          ψ₁₂ = ψ₁.comp ψ₂)) ∧
    -- Part 3: Quantum extension `F_q(A, Δ, σ) = cocommSubalgebra Δ σ` to compact quantum groups:
    -- (a) `cocommSubalgebra Δ σ` is a norm-closed unital `C⋆`-subalgebra of `A`;
    -- (b) A unital `⋆`-homomorphism `Φ : A →⋆ₐ[ℂ] B` restricts to `cocommSubalgebra` iff it maps
    --     `cocommSubalgebra ΔA σA` into `cocommSubalgebra ΔB σB`, which is automatically
    --     satisfied by every quantum group morphism and every quantum anti-comorphism.
    (∀ (A A₂ : Type) [CStarAlgebra A] [CStarAlgebra A₂]
        (Δ : A →⋆ₐ[ℂ] A₂) (σ : A₂ →⋆ₐ[ℂ] A₂),
      IsClosed (cocommSubalgebra Δ σ : Set A)) ∧
    (∀ (A A₂ B B₂ : Type) [CStarAlgebra A] [CStarAlgebra A₂] [CStarAlgebra B] [CStarAlgebra B₂]
        (ΔA : A →⋆ₐ[ℂ] A₂) (σA : A₂ →⋆ₐ[ℂ] A₂)
        (ΔB : B →⋆ₐ[ℂ] B₂) (σB : B₂ →⋆ₐ[ℂ] B₂)
        (Φ : A →⋆ₐ[ℂ] B),
      ((∃ Ψ : cocommSubalgebra ΔA σA →⋆ₐ[ℂ] cocommSubalgebra ΔB σB,
          ∀ a : cocommSubalgebra ΔA σA, (Ψ a : B) = Φ a) ↔
        (∀ a ∈ cocommSubalgebra ΔA σA, Φ a ∈ cocommSubalgebra ΔB σB)) ∧
      ((∃ Φ₂ : A₂ →⋆ₐ[ℂ] B₂,
          (∀ x, Φ₂ (σA x) = σB (Φ₂ x)) ∧
          ((∀ a, ΔB (Φ a) = Φ₂ (ΔA a)) ∨ (∀ a, ΔB (Φ a) = σB (Φ₂ (ΔA a))))) →
        ∀ a ∈ cocommSubalgebra ΔA σA, Φ a ∈ cocommSubalgebra ΔB σB)) ∧
    -- Part 4: Exact classical-quantum compatibility: for compact Hausdorff groups `G, H`,
    -- `cocommSubalgebra (classicalCoprod G) (classicalFlip G) = classFunctionSubalgebra G`, and
    -- `φ*` is cocommutative-preserving iff `φ` is conjugacy-preserving.
    (∀ (G H : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        [CompactSpace G]
        [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
        [CompactSpace H] [T2Space H],
      cocommSubalgebra (classicalCoprod G) (classicalFlip G) = classFunctionSubalgebra G ∧
      ∀ φ : C(G, H),
        (∀ f ∈ cocommSubalgebra (classicalCoprod H) (classicalFlip H),
          ContinuousMap.compStarAlgHom' ℂ ℂ φ f ∈
            cocommSubalgebra (classicalCoprod G) (classicalFlip G)) ↔
        IsConjPreserving φ) := by
  sorry

end OMA.S_mo_358098
