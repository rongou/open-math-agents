import Mathlib.GroupTheory.Coset.Basic

/-!
# Trivialization of the extended principal G-bundle (G × G) / P

Source: https://mathoverflow.net/questions/407382 (question body).

The question notes that for a group `G` and a subgroup `P ≤ G`, the extension of structure group
of the principal `P`-bundle `G → G / P` along the inclusion `P ↪ G` is the associated principal
`G`-bundle `(G × G) / P` (where `(g, h) ~ (g * p, p⁻¹ * h)` for `p ∈ P`), and states that this
extension is always trivial. Here we formalize this algebraic trivialization for an arbitrary
group `G` and subgroup `P ≤ G`: there is a right `G`-equivariant bijection
`Φ : ExtBundle P ≃ (G ⧸ P) × G` compatible with the projection to `G ⧸ P`.

Credit: @yhay81

Not stated here: smooth/Lie/holomorphic/algebraic bundle structures, reductive groups and Levi
quotients `G_L = (G × L) / P`, and the open question on whether there exists a principal bundle
with no trivializable extension along any injective homomorphism.
-/

namespace OMA.S_mo_407382

/-- The equivalence relation `(g, h) ~ (g * p, p⁻¹ * h)` (`p ∈ P`) on `G × G` defining the
associated principal `G`-bundle `(G × G) / P`. -/
def extSetoid {G : Type*} [Group G] (P : Subgroup G) : Setoid (G × G) where
  r a b := ∃ p : P, b.1 = a.1 * (p : G) ∧ b.2 = (p : G)⁻¹ * a.2
  iseqv :=
    { refl := fun _ => ⟨1, by simp, by simp⟩
      symm := by
        rintro a b ⟨p, h1, h2⟩
        refine ⟨p⁻¹, ?_, ?_⟩
        · rw [h1]; simp [mul_assoc]
        · rw [h2]; simp [mul_assoc]
      trans := by
        rintro a b c ⟨p₁, h1, h2⟩ ⟨p₂, h3, h4⟩
        refine ⟨p₁ * p₂, ?_, ?_⟩
        · rw [h3, h1]; simp [mul_assoc]
        · rw [h4, h2]; simp [mul_assoc] }

/-- The total space `(G × G) / P` of the extended principal `G`-bundle. -/
def ExtBundle {G : Type*} [Group G] (P : Subgroup G) : Type _ :=
  Quotient (extSetoid P)

/-- The canonical quotient map `G × G → (G × G) / P`. -/
def mkExt {G : Type*} [Group G] (P : Subgroup G) (a : G × G) : ExtBundle P :=
  Quotient.mk (extSetoid P) a

/-- The right `G`-action `[g, h] · k = [g, h * k]` on `(G × G) / P`. -/
def actR {G : Type*} [Group G] (P : Subgroup G) (q : ExtBundle P) (k : G) : ExtBundle P :=
  Quotient.liftOn q (fun a => mkExt P (a.1, a.2 * k)) fun a b h => by
    rcases h with ⟨p, h1, h2⟩
    exact Quotient.sound ⟨p, h1, by rw [h2, mul_assoc]⟩

/-- The extended principal `G`-bundle `(G × G) / P` is trivial: there exists a bijection
`Φ : ExtBundle P ≃ (G ⧸ P) × G` that is right `G`-equivariant and preserves the projection to
`G ⧸ P`. -/
theorem main :
    ∀ {G : Type*} [Group G] (P : Subgroup G),
      ∃ Φ : ExtBundle P ≃ (G ⧸ P) × G,
        (∀ (g h : G), (Φ (mkExt P (g, h))).1 = (g : G ⧸ P)) ∧
        (∀ (q : ExtBundle P) (k : G), Φ (actR P q k) = ((Φ q).1, (Φ q).2 * k)) := by
  sorry

end OMA.S_mo_407382
