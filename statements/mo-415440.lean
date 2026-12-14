import Mathlib.GroupTheory.Abelianization.Defs

namespace OMA.S_mo_415440

/--
Kan-Thurston theorem and Bousfield-Kan `R`-completion (`mo-415440`):

1. **Perfect groups and vanishing of `H₁(P; ℤ)`**:
   A group `P` is perfect (`commutator P = ⊤`) if and only if its
   abelianization `Abelianization P` is trivial (`Subsingleton`), in which
   case every homomorphism `P →* A` into a commutative group `A` is trivial.
2. **Triviality of pulled-back local systems on `K(P, 1)`**:
   For any exact sequence of groups `1 → P --i--> G --q--> Q → 1`
   (`i.range = q.ker`), any local coefficient system on `X` (modeled by a
   monodromy homomorphism `α : Q →* H`) pulls back along `q ∘ i` to the
   trivial homomorphism `1 : P →* H`.
3. **Pullback along the universal cover `E(G/P) → K(G/P, 1)`**:
   For `1 → P --i--> G --q--> Q → 1` with `i` injective, `i` restricts to
   a group isomorphism `P ≃* q.ker`, corresponding to pulling back the
   Kan-Thurston fibration `K(P, 1) → K(G, 1) → K(G/P, 1)` along the
   contractible universal cover `E(G/P) → K(G/P, 1)`.
4. **General Five-Lemma for homotopy/spectral-sequence comparison**:
   In any commutative 5-term ladder of group homomorphisms with exact middle
   rows (as in the long exact sequence of homotopy/homology groups for a
   morphism of fibrations `K(P, 1) → K(G, 1) → K(G/P, 1)` to
   `ℤ_∞ K(P, 1) → ℤ̇_∞ K(G, 1) → K(G/P, 1)`), if `α` is surjective, `ε` is
   injective, and `β, δ` are bijective, then `γ` is bijective.
-/
theorem main :
    (∀ (P : Type*) [Group P],
        (commutator P = ⊤ ↔ Subsingleton (Abelianization P)) ∧
        (commutator P = ⊤ → ∀ (A : Type*) [CommGroup A] (φ : P →* A), φ = 1)) ∧
    (∀ {P G Q H : Type*} [Group P] [Group G] [Group Q] [Group H]
        (i : P →* G) (q : G →* Q),
        i.range = q.ker →
        ∀ (α : Q →* H), (α.comp q).comp i = 1) ∧
    (∀ {P G Q : Type*} [Group P] [Group G] [Group Q]
        (i : P →* G) (q : G →* Q),
        Function.Injective i → i.range = q.ker →
        Nonempty (P ≃* q.ker)) ∧
    (∀ {A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : Type*}
        [Group A₁] [Group B₁] [Group C₁] [Group D₁] [Group E₁]
        [Group A₂] [Group B₂] [Group C₂] [Group D₂] [Group E₂]
        (f₁ : A₁ →* B₁) (g₁ : B₁ →* C₁) (h₁ : C₁ →* D₁) (k₁ : D₁ →* E₁)
        (f₂ : A₂ →* B₂) (g₂ : B₂ →* C₂) (h₂ : C₂ →* D₂) (k₂ : D₂ →* E₂)
        (α : A₁ →* A₂) (β : B₁ →* B₂) (γ : C₁ →* C₂) (δ : D₁ →* D₂) (ε : E₁ →* E₂),
        f₁.range = g₁.ker → g₁.range = h₁.ker → h₁.range = k₁.ker →
        f₂.range = g₂.ker → g₂.range = h₂.ker → h₂.range = k₂.ker →
        β.comp f₁ = f₂.comp α →
        γ.comp g₁ = g₂.comp β →
        δ.comp h₁ = h₂.comp γ →
        ε.comp k₁ = k₂.comp δ →
        Function.Surjective α →
        Function.Bijective β →
        Function.Bijective δ →
        Function.Injective ε →
        Function.Bijective γ) := by
  sorry

end OMA.S_mo_415440
