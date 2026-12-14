import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Non-isomorphic extensions `P, P'` of abelian varieties fitting in a diagram with `g = id` and `h = [2]`

Source: https://mathoverflow.net/questions/57919

Credit: @yhay81

The second question asks: given two extensions `0 → G → P → A → 0` and `0 → G → P' → A → 0`
of an elliptic curve `A` by an abelian variety `G` fitting into a commutative diagram with
an isomorphism `g : G → G`, an isogeny `h : A → A` with kernel `(ℤ/nℤ)²`, and `f : P → P'`,
must `P` and `P'` be isomorphic (not necessarily fitting into the diagram)?

As shown in the posted answer, the answer is no: take non-isogenous non-CM elliptic curves
`E₁, E₂` (`End(Eᵢ) = ℤ`, `Hom(E₁, E₂) = Hom(E₂, E₁) = 0`) and nontrivial 5-torsion points
`P₁ ∈ E₁[5]`, `P₂ ∈ E₂[5]`. Form the 5-quotients
`P = (E₁ × E₂) / ⟨(P₁, -P₂)⟩` and `P' = (E₁ × E₂) / ⟨(P₁, -2 P₂)⟩`.
We prove:
1. The endomorphism `(x, y) ↦ (x, 2 • y)` of `E₁ × E₂` maps `K = ⟨(P₁, -P₂)⟩` into
   `K' = ⟨(P₁, -2 • P₂)⟩`, inducing a morphism `f : P →+ P'` that commutes with `g = id_{E₁}`
   on the subobject `E₁` and `h = [2]` on the quotient `E₂`.
2. Yet no automorphism `Φ : (E₁ × E₂) ≃+ (E₁ × E₂)` (from the endomorphism ring
   `End(E₁ × E₂) ≃ ℤ × ℤ`) maps `K` into `K'`, because every such automorphism has the form
   `(x, y) ↦ (ε₁ • x, ε₂ • y)` with `ε₁, ε₂ ∈ {1, -1}`, and `2 ε₁ - ε₂ ∈ {-3, -1, 1, 3}`
   is never divisible by `5`.
-/

namespace OMA.S_mo_57919

/-- The cyclic subgroup `K = ⟨(P₁, -P₂)⟩ ≤ E₁ × E₂`. -/
def kerP {E₁ E₂ : Type} [AddCommGroup E₁] [AddCommGroup E₂] (P₁ : E₁) (P₂ : E₂) :
    AddSubgroup (E₁ × E₂) where
  carrier := {p | ∃ k : ℤ, p = (k • P₁, -(k • P₂))}
  add_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₁ + k₂, ?_⟩
    apply Prod.ext
    · exact (add_zsmul P₁ k₁ k₂).symm
    · dsimp only
      rw [add_zsmul, neg_add]
      rfl
  zero_mem' := ⟨0, by simp; rfl⟩
  neg_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    apply Prod.ext
    · exact (neg_zsmul P₁ k).symm
    · dsimp only
      rw [neg_zsmul, neg_neg]
      exact neg_neg _

/-- The cyclic subgroup `K' = ⟨(P₁, -2 • P₂)⟩ ≤ E₁ × E₂`. -/
def kerP' {E₁ E₂ : Type} [AddCommGroup E₁] [AddCommGroup E₂] (P₁ : E₁) (P₂ : E₂) :
    AddSubgroup (E₁ × E₂) where
  carrier := {p | ∃ k : ℤ, p = (k • P₁, -(k • ((2 : ℤ) • P₂)))}
  add_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₁ + k₂, ?_⟩
    apply Prod.ext
    · exact (add_zsmul P₁ k₁ k₂).symm
    · dsimp only
      rw [add_zsmul, neg_add]
      rfl
  zero_mem' := ⟨0, by simp; rfl⟩
  neg_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    apply Prod.ext
    · exact (neg_zsmul P₁ k).symm
    · dsimp only
      rw [neg_zsmul, neg_neg]
      exact neg_neg _

theorem main :
    ∀ (E₁ E₂ : Type) [AddCommGroup E₁] [AddCommGroup E₂]
      (P₁ : E₁) (P₂ : E₂)
      (_hord₁ : ∀ k : ℤ, k • P₁ = 0 ↔ (5 : ℤ) ∣ k)
      (_hord₂ : ∀ k : ℤ, k • P₂ = 0 ↔ (5 : ℤ) ∣ k)
      (_hEnd₁ : ∀ φ : E₁ →+ E₁, ∃ m : ℤ, ∀ x, φ x = m • x)
      (_hEnd₂ : ∀ φ : E₂ →+ E₂, ∃ m : ℤ, ∀ x, φ x = m • x)
      (_hfaith₁ : ∀ m : ℤ, (∀ x : E₁, m • x = 0) → m = 0)
      (_hfaith₂ : ∀ m : ℤ, (∀ x : E₂, m • x = 0) → m = 0)
      (_hHom₁₂ : ∀ φ : E₁ →+ E₂, ∀ x, φ x = 0)
      (_hHom₂₁ : ∀ φ : E₂ →+ E₁, ∀ x, φ x = 0),
      (∃ f : ((E₁ × E₂) ⧸ kerP P₁ P₂) →+ ((E₁ × E₂) ⧸ kerP' P₁ P₂),
        (∀ x : E₁, f (QuotientAddGroup.mk (x, (0 : E₂))) = QuotientAddGroup.mk (x, (0 : E₂))) ∧
        (∀ x : E₁, ∀ y : E₂, f (QuotientAddGroup.mk (x, y)) = QuotientAddGroup.mk (x, (2 : ℤ) • y))) ∧
      ¬ ∃ Φ : (E₁ × E₂) ≃+ (E₁ × E₂),
        ∀ p : E₁ × E₂, p ∈ kerP P₁ P₂ → Φ p ∈ kerP' P₁ P₂ := by
  sorry

end OMA.S_mo_57919
