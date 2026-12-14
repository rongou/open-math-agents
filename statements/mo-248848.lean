import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs

/-! # Twisted de Rham cohomology vs. group cohomology (degrees 0 and 1)
Source: https://mathoverflow.net/questions/248848
Credit: @yhay81

In Goldman's paper "The symplectic nature of fundamental groups of surfaces"
(Section 1.8), for a flat principal `G`-bundle `P → M` over an aspherical
manifold `M = K(Γ, 1)` with holonomy `φ : Γ → G`, the twisted de Rham
cohomology `H^*(M; ad P)` is isomorphic to the group cohomology
`H^*(Γ; 𝔤_{Ad_φ})`.

Pulling back to the contractible universal cover `M̃` identifies the twisted
de Rham complex `Ω^*(M; ad P)` with the `Γ`-invariant subcomplex
`(Ω^*(M̃; 𝔤_{Ad_φ}))^Γ` of an exact `Γ`-equivariant resolution
`0 → V --i--> C⁰ --d⁰--> C¹ --d¹--> C²` in which `C⁰` is `H¹`-acyclic
(`H¹(Γ; C⁰) = 0`).

We formalize the canonical degree-0 and degree-1 cohomology isomorphisms
`H⁰((C^•)^Γ) ≅ H⁰(Γ; V)` and `H¹((C^•)^Γ) ≅ H¹(Γ; V)` via the connecting
correspondence `Rel α z ↔ ∃ f : C⁰, d⁰ f = α ∧ ∀ g, i (z g) = g • f - f`:
1. In degree 0, `i` restricts to a bijection between `V^Γ` and
   `{c ∈ (C⁰)^Γ | d⁰ c = 0}`.
2. In degree 1, every `Γ`-invariant closed `α ∈ C¹` (`d¹ α = 0`) corresponds
   to a 1-cocycle `z : Γ → V` (`z (g * h) = g • z h + z g`); every 1-cocycle
   `z` arises from some `Γ`-invariant closed `α` (surjectivity, using
   `H¹(Γ; C⁰) = 0`); the correspondence is additive; and two `Γ`-invariant
   closed forms differ by a `Γ`-invariant exact form `d⁰ f` (`f ∈ (C⁰)^Γ`)
   if and only if their 1-cocycles differ by a 1-coboundary `g ↦ g • v - v`
   (well-definedness and injectivity).
-/

namespace OMA.S_mo_248848

/-- `z : Γ → V` is a 1-cocycle (crossed homomorphism) for the `Γ`-module `V`. -/
def IsCocycle {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
    (z : Γ → V) : Prop :=
  ∀ g h : Γ, z (g * h) = g • z h + z g

/-- `z : Γ → V` is a 1-coboundary for the `Γ`-module `V`. -/
def IsCoboundary {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
    (z : Γ → V) : Prop :=
  ∃ v : V, ∀ g : Γ, z g = g • v - v

theorem main :
    ∀ {Γ V C0 C1 C2 : Type*} [Group Γ]
      [AddCommGroup V] [DistribMulAction Γ V]
      [AddCommGroup C0] [DistribMulAction Γ C0]
      [AddCommGroup C1] [DistribMulAction Γ C1]
      [AddCommGroup C2] [DistribMulAction Γ C2]
      (i : V →+ C0) (d0 : C0 →+ C1) (d1 : C1 →+ C2),
      -- Γ-equivariance of i, d0, d1
      (∀ (g : Γ) (v : V), i (g • v) = g • i v) →
      (∀ (g : Γ) (c : C0), d0 (g • c) = g • d0 c) →
      (∀ (g : Γ) (α : C1), d1 (g • α) = g • d1 α) →
      -- Exactness of 0 → V --i--> C0 --d0--> C1 --d1--> C2
      Function.Injective i →
      (∀ c : C0, d0 c = 0 ↔ ∃ v : V, i v = c) →
      (∀ α : C1, d1 α = 0 ↔ ∃ c : C0, d0 c = α) →
      -- H^1-acyclicity of C0
      (∀ w : Γ → C0, IsCocycle w → IsCoboundary w) →
      let Rel : C1 → (Γ → V) → Prop :=
        fun α z => ∃ f : C0, d0 f = α ∧ ∀ g : Γ, i (z g) = g • f - f
      -- Degree 0 isomorphism: V^Γ ≅ ker(d0|_{(C0)^Γ})
      (∀ c : C0, ((∀ g : Γ, g • c = c) ∧ d0 c = 0) ↔
        ∃ v : V, (∀ g : Γ, g • v = v) ∧ i v = c) ∧
      -- Degree 1: existence (every invariant closed 1-form gives a 1-cocycle)
      (∀ α : C1, (∀ g : Γ, g • α = α) → d1 α = 0 →
        ∃ z : Γ → V, IsCocycle z ∧ Rel α z) ∧
      -- Degree 1: surjectivity (every 1-cocycle comes from an invariant closed 1-form)
      (∀ z : Γ → V, IsCocycle z →
        ∃ α : C1, (∀ g : Γ, g • α = α) ∧ d1 α = 0 ∧ Rel α z) ∧
      -- Degree 1: additivity
      (∀ (α₁ α₂ : C1) (z₁ z₂ : Γ → V),
        Rel α₁ z₁ → Rel α₂ z₂ → Rel (α₁ + α₂) (fun g => z₁ g + z₂ g)) ∧
      -- Degree 1: well-definedness and injectivity on H^1
      (∀ (α₁ α₂ : C1) (z₁ z₂ : Γ → V),
        Rel α₁ z₁ → Rel α₂ z₂ →
        ((∃ f : C0, (∀ g : Γ, g • f = f) ∧ d0 f = α₁ - α₂) ↔
          IsCoboundary (fun g => z₁ g - z₂ g))) := by
  sorry

end OMA.S_mo_248848
