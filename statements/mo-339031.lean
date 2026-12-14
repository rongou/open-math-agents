import Mathlib.Algebra.Group.Basic

/-!
# Conjugation quandle axioms and Artin braid relation

Source: https://mathoverflow.net/questions/339031 (question body, conjugation quandle
`x ▷ y = x * y * x⁻¹` and braid generator action `σ(x₁, x₂) = (x₁ ▷ x₂, x₁)`).
Credit: @yhay81

The question introduces the colored braid groupoid `ℬₙᴳ` for a conjugation quandle
`x ▷ y = x * y * x⁻¹` of a group `G`, with braid generator action `σ(x₁, x₂) = (x₁ ▷ x₂, x₁)`.
We formalize the foundational algebraic facts for any group `G`:
1. Idempotence: `x ▷ x = x`.
2. Invertibility of left translation: `y ↦ x ▷ y` is bijective for every `x : G`.
3. Left self-distributivity: `x ▷ (y ▷ z) = (x ▷ y) ▷ (x ▷ z)`.
4. `σ : G × G → G × G` is bijective.
5. On `G × G × G`, the induced maps `σ₁` (acting on the first two coordinates) and `σ₂`
   (acting on the last two coordinates) satisfy the Artin braid relation
   `σ₁ ∘ σ₂ ∘ σ₁ = σ₂ ∘ σ₁ ∘ σ₂`.

Not stated here: the cohomology of the colored braid groupoid `ℬₙᴳ` for Lie groups `G`.
-/

namespace OMA.S_mo_339031

/-- The conjugation quandle operation `x ▷ y = x * y * x⁻¹` on a group `G`. -/
def conjOp {G : Type} [Group G] (x y : G) : G := x * y * x⁻¹

/-- The braid generator action `σ(x, y) = (x ▷ y, x)` on `G × G`. -/
def braidMap {G : Type} [Group G] (p : G × G) : G × G := (conjOp p.1 p.2, p.1)

/-- Action of the first braid generator `σ₁` on `G × G × G`. -/
def sigma1 {G : Type} [Group G] (t : G × G × G) : G × G × G :=
  ((braidMap (t.1, t.2.1)).1, (braidMap (t.1, t.2.1)).2, t.2.2)

/-- Action of the second braid generator `σ₂` on `G × G × G`. -/
def sigma2 {G : Type} [Group G] (t : G × G × G) : G × G × G :=
  (t.1, (braidMap (t.2.1, t.2.2)).1, (braidMap (t.2.1, t.2.2)).2)

theorem main : ∀ (G : Type) [Group G],
    (∀ x : G, conjOp x x = x) ∧
    (∀ x : G, Function.Bijective (conjOp x)) ∧
    (∀ x y z : G, conjOp x (conjOp y z) = conjOp (conjOp x y) (conjOp x z)) ∧
    Function.Bijective (braidMap (G := G)) ∧
    (∀ t : G × G × G, sigma1 (sigma2 (sigma1 t)) = sigma2 (sigma1 (sigma2 t))) := by
  sorry

end OMA.S_mo_339031
