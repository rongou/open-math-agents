import Mathlib.GroupTheory.SemidirectProduct

/-!
# Brown-Spencer construction of a strict 2-group from a crossed module

Source: https://mathoverflow.net/questions/353500 (question body).

In discussing strict and weak 2-groups, the question cites the Brown-Spencer equivalence
between crossed modules `(G, H, τ : H →* G, α : G →* MulAut H)` and strict 2-groups
(group objects in groupoids / category objects in `Grp`).

Here we formalize the Brown-Spencer construction turning a crossed module `(G, H, τ, α)`
(satisfying equivariance `τ (α g h) = g * τ h * g⁻¹` and the Peiffer identity
`α (τ h₁) h₂ = h₁ * h₂ * h₁⁻¹`) into a strict 2-group on the semidirect product `H ⋊[α] G`:
1. Source `s(h, g) = g`, target `t(h, g) = τ h * g`, and identity `e(g) = (1, g)` are group
   homomorphisms with `s ∘ e = id` and `t ∘ e = id`.
2. Vertical composition `vcomp (h₂, g₂) (h₁, g₁) = (h₂ * h₁, g₁)` and vertical inverse
   `vinv (h, g) = (h⁻¹, τ h * g)` satisfy the groupoid axioms (compatibility with `s, t`,
   associativity, left/right units, and left/right inverses).
3. Vertical composition satisfies the interchange law with the semidirect product group
   multiplication:
   `vcomp (a₂ * b₂) (a₁ * b₁) = vcomp a₂ a₁ * vcomp b₂ b₁` whenever `s a₂ = t a₁` and `s b₂ = t b₁`.

Credit: @yhay81

Not stated here: the inverse functor from strict 2-groups to crossed modules, equivalence of
categories, or weak 2-groups / non-abelian gerbes.
-/

namespace OMA.S_mo_353500

/-- Source map `s(h, g) = g` on `H ⋊[α] G`. -/
def src {G H : Type} [Group G] [Group H] {α : G →* MulAut H} (x : H ⋊[α] G) : G :=
  x.right

/-- Target map `t(h, g) = τ h * g` on `H ⋊[α] G`. -/
def tgt {G H : Type} [Group G] [Group H] {α : G →* MulAut H} (τ : H →* G) (x : H ⋊[α] G) : G :=
  τ x.left * x.right

/-- Identity morphism map `e(g) = (1, g)` into `H ⋊[α] G`. -/
def idMor {G H : Type} [Group G] [Group H] {α : G →* MulAut H} (g : G) : H ⋊[α] G :=
  ⟨1, g⟩

/-- Vertical composition of composable morphisms in `H ⋊[α] G`. -/
def vcomp {G H : Type} [Group G] [Group H] {α : G →* MulAut H} (b a : H ⋊[α] G) : H ⋊[α] G :=
  ⟨b.left * a.left, a.right⟩

/-- Vertical inverse of a morphism in `H ⋊[α] G`. -/
def vinv {G H : Type} [Group G] [Group H] {α : G →* MulAut H} (τ : H →* G) (a : H ⋊[α] G) :
    H ⋊[α] G :=
  ⟨a.left⁻¹, τ a.left * a.right⟩

theorem main :
    ∀ (G H : Type) [Group G] [Group H] (τ : H →* G) (α : G →* MulAut H),
      (∀ (g : G) (h : H), τ (α g h) = g * τ h * g⁻¹) →
      (∀ (h₁ h₂ : H), α (τ h₁) h₂ = h₁ * h₂ * h₁⁻¹) →
      (∀ x y : H ⋊[α] G, src (x * y) = src x * src y) ∧
      (∀ x y : H ⋊[α] G, tgt τ (x * y) = tgt τ x * tgt τ y) ∧
      (∀ g₁ g₂ : G, idMor (α := α) (g₁ * g₂) = idMor g₁ * idMor g₂) ∧
      (∀ g : G, src (idMor (α := α) g) = g ∧ tgt τ (idMor (α := α) g) = g) ∧
      (∀ a b c : H ⋊[α] G, vcomp c (vcomp b a) = vcomp (vcomp c b) a) ∧
      (∀ a : H ⋊[α] G,
        vcomp (idMor (tgt τ a)) a = a ∧
        vcomp a (idMor (src a)) = a ∧
        src (vinv τ a) = tgt τ a ∧
        tgt τ (vinv τ a) = src a ∧
        vcomp (vinv τ a) a = idMor (src a) ∧
        vcomp a (vinv τ a) = idMor (tgt τ a)) ∧
      (∀ a₁ a₂ b₁ b₂ : H ⋊[α] G,
        src a₂ = tgt τ a₁ → src b₂ = tgt τ b₁ →
        vcomp (a₂ * b₂) (a₁ * b₁) = vcomp a₂ a₁ * vcomp b₂ b₁) := by
  sorry

end OMA.S_mo_353500
