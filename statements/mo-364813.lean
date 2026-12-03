import Mathlib

/-!
# Vanishing of intertwiners between external tensor products

Source: https://mathoverflow.net/questions/364813

The question asks whether vanishing of the intertwining space from `ρ₁` to `π₁`
implies vanishing for the external tensor products `ρ₁ ⊠ ρ₂` and `π₁ ⊠ π₂`
of smooth representations of p-adic groups, with `π₂` admissible.

Formalization notes.
* The groups are finite-dimensional analytic Lie groups over `ℚ_[p]`, with
  their Hausdorff, locally compact, totally disconnected group topologies.
  This includes analytic groups over finite extensions by restriction of scalars.
* The representations are complex. Smooth
  means every vector is fixed by an open subgroup. Admissible means
  the fixed subspace of each compact open subgroup is finite-dimensional.
* Pull the two actions back to the product group along its coordinate
  projections, then take Mathlib's tensor product of representations.
* Both vanishing conditions say every bundled intertwiner equals zero.
-/

namespace OMA.S_mo_364813

open Representation
open scoped ContDiff Manifold TensorProduct

noncomputable def external
    {G H V W : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (τ : Representation ℂ H W) :
    Representation ℂ (G × H) (V ⊗[ℂ] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (τ.comp (MonoidHom.snd G H))

def Smooth
    {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v : V, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ v ∈ Representation.invariants (ρ.comp U.subtype)

def Admissible
    {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → IsCompact (U : Set G) →
    FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype))

theorem main : ∀ (p dG dH : ℕ) [Fact p.Prime]
    {G H V₁ W₁ V₂ W₂ : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [ChartedSpace (Fin dG → ℚ_[p]) G]
    [IsManifold (𝓘(ℚ_[p], Fin dG → ℚ_[p])) ω G]
    [LieGroup (𝓘(ℚ_[p], Fin dG → ℚ_[p])) ω G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [ChartedSpace (Fin dH → ℚ_[p]) H]
    [IsManifold (𝓘(ℚ_[p], Fin dH → ℚ_[p])) ω H]
    [LieGroup (𝓘(ℚ_[p], Fin dH → ℚ_[p])) ω H]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₂] [Module ℂ W₂]
    (ρ₁ : Representation ℂ G V₁) (π₁ : Representation ℂ G W₁)
    (ρ₂ : Representation ℂ H V₂) (π₂ : Representation ℂ H W₂)
    (_ : Smooth ρ₁) (_ : Smooth π₁) (_ : Smooth ρ₂) (_ : Smooth π₂)
    (_ : Admissible π₂)
    (h : ∀ f : IntertwiningMap ρ₁ π₁, f = 0),
    ∀ f : IntertwiningMap (external ρ₁ ρ₂) (external π₁ π₂), f = 0 := by
  sorry

end OMA.S_mo_364813
