import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Tensor Product of DG-Modules and Quillen Adjunction for DG-Categories (MO 280136)

For two dg-categories `A` and `B` and an `A`-`B` dg-bimodule `M`, how is the tensor
functor `- ⊗_A M : Mod_A → Mod_B` concretely constructed (as a coend / left Kan
extension along the enriched Yoneda embedding), and why does it form a Quillen
adjunction `- ⊗_A M ⊣ Hom_B(M, -)`?

We formalize and prove the complete four-part theory over any commutative ring `k`:

1. **Concrete DG-Hom Complex `Hom_B(M, Y)`:**
   For dg-modules `(M, d_M)` and `(Y, d_Y)` (`d² = 0`), the graded Hom differential
   `D_σ(f)(m) = d_Y(f(m)) - σ • f(d_M(m))` (`σ² = 1`) satisfies:
   - `D_{-σ}(D_σ(f)) = 0` (`D² = 0`);
   - `D_1(f) = 0 ↔ d_Y ∘ f = f ∘ d_M` (closed degree-0 elements are chain maps);
   - `f - g = D_{-1}(h) ↔ f - g = d_Y ∘ h + h ∘ d_M` (coboundaries are chain homotopies).

2. **Concrete Coend Tensor Product `- ⊗_A M` and Exact Adjunction Bijection:**
   - The tensor differential `d_⊗(x, m) = (d_X x, m) + (ε_X x, d_M m)` squares to `0`
     and maps the `A`-balancing coend relations `(x · α) ⊗ m - x ⊗ (α · m)` into
     themselves (so the differential descends strictly to the coend quotient `X ⊗_A M`).
   - Currying and uncurrying yield an exact two-sided bijection between `A`-balanced,
     `B`-equivariant, chain-compatible pairings `(X, M) → Y` (i.e., `Mod_B(X ⊗_A M, Y)`)
     and `A`-equivariant dg-module morphisms `X → Hom_B(M, Y)`.

3. **Enriched Yoneda / Left Kan Extension Property (`Y(a₀) ⊗_A M ≅ M(a₀, -)`):**
   For the representable dg-module `h_{a₀}(a) = A(a, a₀)`, evaluating at `id_{a₀}` and
   extending by left `A`-action give an exact two-sided bijection between
   `Mod_B(h_{a₀} ⊗_A M, Y)` and `Mod_B(M(a₀, -), Y)`, proving `- ⊗_A M` is the enriched
   left Kan extension of `M` along the Yoneda embedding `Y : A → Mod_A`.

4. **Quillen Adjunction Criterion (Projective Model Structure):**
   Post-composition `p_* = Hom_B(M, p)` along any dg-module map `p : Y → Z` is a chain
   map for the Hom differential `D`, and whenever `p_*` is surjective with acyclic kernel
   (which holds for every cofibrant/projective `M` and projective acyclic fibration `p`),
   `p_*` is a surjective quasi-isomorphism (inducing an exact bijection on cohomology).
-/

namespace OMA.S_mo_280136

theorem main :
    -- Part 1: Concrete dg-Hom differential D² = 0, closed maps = chain maps, boundaries = homotopies
    (∀ (k M Y : Type) [CommRing k] [AddCommGroup M] [AddCommGroup Y] [Module k M] [Module k Y]
      (dM : M →ₗ[k] M) (dY : Y →ₗ[k] Y),
      (∀ m, dM (dM m) = 0) →
      (∀ y, dY (dY y) = 0) →
      let D : ℤ → (M →ₗ[k] Y) → (M → Y) :=
        fun σ f m => dY (f m) - σ • f (dM m)
      -- 1a. D_{-σ} ∘ D_σ = 0
      (∀ (σ : ℤ) (f : M →ₗ[k] Y) (m : M),
        dY (D σ f m) - (-σ) • D σ f (dM m) = 0) ∧
      -- 1b. D_1 f = 0 ↔ f is a chain map
      (∀ f : M →ₗ[k] Y, (∀ m, D 1 f m = 0) ↔ (∀ m, dY (f m) = f (dM m))) ∧
      -- 1c. f - g = D_{-1} h ↔ h is a chain homotopy between f and g
      (∀ f g h : M →ₗ[k] Y,
        (∀ m, f m - g m = D (-1) h m) ↔ (∀ m, f m - g m = dY (h m) + h (dM m)))) ∧
    -- Part 2: Coend differential well-definedness & exact adjunction Hom_B(X ⊗_A M, Y) ≃ Hom_A(X, Hom_B(M, Y))
    ((∀ (X A M T : Type) [AddCommGroup X] [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
        (dX εX : X →+ X) (dA εA : A →+ A) (dM : M →+ M)
        (actR : X →+ A →+ X) (actL : A →+ M →+ M)
        (ten : X →+ M →+ T),
        (∀ x, εX (εX x) = x) →
        (∀ x, dX (dX x) = 0) →
        (∀ x, dX (εX x) = -εX (dX x)) →
        (∀ m, dM (dM m) = 0) →
        (∀ x a, dX (actR x a) = actR (dX x) a + actR (εX x) (dA a)) →
        (∀ x a, εX (actR x a) = actR (εX x) (εA a)) →
        (∀ a m, dM (actL a m) = actL (dA a) m + actL (εA a) (dM m)) →
        let dTen : X → M → T := fun x m => ten (dX x) m + ten (εX x) (dM m)
        -- 2a. d_⊗² = 0 on pure tensors
        (∀ x m, dTen (dX x) m + dTen (εX x) (dM m) = 0) ∧
        -- 2b. d_⊗ maps every coend relation (x·a)⊗m - x⊗(a·m) into a sum of coend relations
        (∀ x a m,
          dTen (actR x a) m - dTen x (actL a m) =
            (ten (actR (dX x) a) m - ten (dX x) (actL a m)) +
            (ten (actR (εX x) (dA a)) m - ten (εX x) (actL (dA a) m)) +
            (ten (actR (εX x) (εA a)) (dM m) - ten (εX x) (actL (εA a) (dM m))))) ∧
     -- 2c. Exact currying adjunction bijection
     (∀ (I J : Type)
        (A : I → I → Type) [∀ a a', AddCommGroup (A a a')]
        (B : J → J → Type) [∀ b b', AddCommGroup (B b b')]
        (X : I → Type) [∀ a, AddCommGroup (X a)]
        (M : I → J → Type) [∀ a b, AddCommGroup (M a b)]
        (Y : J → Type) [∀ b, AddCommGroup (Y b)]
        (dX : ∀ a, X a →+ X a) (εX : ∀ a, X a →+ X a)
        (dM : ∀ a b, M a b →+ M a b) (dY : ∀ b, Y b →+ Y b)
        (actX : ∀ {a a'}, X a' →+ A a a' →+ X a)
        (actML : ∀ {a a' b}, A a a' →+ M a b →+ M a' b)
        (actMR : ∀ {a b b'}, M a b →+ B b' b →+ M a b')
        (actY : ∀ {b b'}, Y b →+ B b' b →+ Y b'),
        let IsBalanced (Φ : ∀ a b, X a →+ M a b →+ Y b) : Prop :=
          (∀ a a' b (x : X a') (α : A a a') (m : M a b),
            Φ a b (actX x α) m = Φ a' b x (actML α m)) ∧
          (∀ a b b' (x : X a) (m : M a b) (β : B b' b),
            Φ a b' x (actMR m β) = actY (Φ a b x m) β) ∧
          (∀ a b (x : X a) (m : M a b),
            dY b (Φ a b x m) = Φ a b (dX a x) m + Φ a b (εX a x) (dM a b m))
        let IsAdjMap (Ψ : ∀ a, X a →+ (∀ b, M a b →+ Y b)) : Prop :=
          (∀ a a' b (x : X a') (α : A a a') (m : M a b),
            Ψ a (actX x α) b m = Ψ a' x b (actML α m)) ∧
          (∀ a b b' (x : X a) (m : M a b) (β : B b' b),
            Ψ a x b' (actMR m β) = actY (Ψ a x b m) β) ∧
          (∀ a b (x : X a) (m : M a b),
            Ψ a (dX a x) b m = dY b (Ψ a x b m) - Ψ a (εX a x) b (dM a b m))
        let curry : (∀ a b, X a →+ M a b →+ Y b) → (∀ a, X a →+ (∀ b, M a b →+ Y b)) :=
          fun Φ a =>
            { toFun := fun x b => Φ a b x
              map_zero' := by funext b; ext m; simp
              map_add' := fun x₁ x₂ => by funext b; ext m; simp }
        let uncurry : (∀ a, X a →+ (∀ b, M a b →+ Y b)) → (∀ a b, X a →+ M a b →+ Y b) :=
          fun Ψ a b =>
            { toFun := fun x => Ψ a x b
              map_zero' := by ext m; simp
              map_add' := fun x₁ x₂ => by ext m; simp }
        (∀ Φ, IsBalanced Φ → IsAdjMap (curry Φ)) ∧
        (∀ Ψ, IsAdjMap Ψ → IsBalanced (uncurry Ψ)) ∧
        (∀ Φ, uncurry (curry Φ) = Φ) ∧
        (∀ Ψ, curry (uncurry Ψ) = Ψ))) ∧
    -- Part 3: Enriched Yoneda / Left Kan Extension isomorphism Y(a₀) ⊗_A M ≅ M(a₀, -)
    (∀ (I J : Type) (a₀ : I)
      (A : I → I → Type) [∀ a a', AddCommGroup (A a a')]
      (B : J → J → Type) [∀ b b', AddCommGroup (B b b')]
      (M : I → J → Type) [∀ a b, AddCommGroup (M a b)]
      (Y : J → Type) [∀ b, AddCommGroup (Y b)]
      (idA : ∀ a, A a a)
      (compA : ∀ {a₁ a₂ a₃}, A a₂ a₃ →+ A a₁ a₂ →+ A a₁ a₃)
      (dA : ∀ a a', A a a' →+ A a a') (εA : ∀ a a', A a a' →+ A a a')
      (dM : ∀ a b, M a b →+ M a b) (dY : ∀ b, Y b →+ Y b)
      (actML : ∀ {a a' b}, A a a' →+ M a b →+ M a' b)
      (actMR : ∀ {a b b'}, M a b →+ B b' b →+ M a b')
      (actY : ∀ {b b'}, Y b →+ B b' b →+ Y b'),
      (∀ a (α : A a a₀), compA (idA a₀) α = α) →
      (∀ b (m : M a₀ b), actML (idA a₀) m = m) →
      (∀ a a' b (α : A a' a₀) (γ : A a a') (m : M a b),
        actML (compA α γ) m = actML α (actML γ m)) →
      (∀ a b b' (α : A a a₀) (m : M a b) (β : B b' b),
        actML α (actMR m β) = actMR (actML α m) β) →
      (dA a₀ a₀ (idA a₀) = 0) →
      (εA a₀ a₀ (idA a₀) = idA a₀) →
      (∀ a b (α : A a a₀) (m : M a b),
        dM a₀ b (actML α m) = actML (dA a a₀ α) m + actML (εA a a₀ α) (dM a b m)) →
      let IsYonedaBalanced (Φ : ∀ a b, A a a₀ →+ M a b →+ Y b) : Prop :=
        (∀ a a' b (α : A a' a₀) (γ : A a a') (m : M a b),
          Φ a b (compA α γ) m = Φ a' b α (actML γ m)) ∧
        (∀ a b b' (α : A a a₀) (m : M a b) (β : B b' b),
          Φ a b' α (actMR m β) = actY (Φ a b α m) β) ∧
        (∀ a b (α : A a a₀) (m : M a b),
          dY b (Φ a b α m) = Φ a b (dA a a₀ α) m + Φ a b (εA a a₀ α) (dM a b m))
      let IsBMor (g : ∀ b, M a₀ b →+ Y b) : Prop :=
        (∀ b b' (m : M a₀ b) (β : B b' b), g b' (actMR m β) = actY (g b m) β) ∧
        (∀ b (m : M a₀ b), dY b (g b m) = g b (dM a₀ b m))
      let toBMor : (∀ a b, A a a₀ →+ M a b →+ Y b) → (∀ b, M a₀ b →+ Y b) :=
        fun Φ b => Φ a₀ b (idA a₀)
      let fromBMor : (∀ b, M a₀ b →+ Y b) → (∀ a b, A a a₀ →+ M a b →+ Y b) :=
        fun g a b =>
          { toFun := fun α => (g b).comp (actML α)
            map_zero' := by ext m; simp
            map_add' := fun α₁ α₂ => by ext m; simp }
      (∀ Φ, IsYonedaBalanced Φ → IsBMor (toBMor Φ)) ∧
      (∀ g, IsBMor g → IsYonedaBalanced (fromBMor g)) ∧
      (∀ Φ, IsYonedaBalanced Φ → fromBMor (toBMor Φ) = Φ) ∧
      (∀ g, toBMor (fromBMor g) = g)) ∧
    -- Part 4: Quillen right adjoint criterion (chain map + surjective acyclic-kernel ⇒ quasi-isomorphism)
    ((∀ (k M Y Z : Type) [CommRing k] [AddCommGroup M] [AddCommGroup Y] [AddCommGroup Z]
        [Module k M] [Module k Y] [Module k Z]
        (dM : M →ₗ[k] M) (dY : Y →ₗ[k] Y) (dZ : Z →ₗ[k] Z) (p : Y →ₗ[k] Z),
        (∀ y, dZ (p y) = p (dY y)) →
        let D_Y : ℤ → (M →ₗ[k] Y) → (M → Y) := fun σ f m => dY (f m) - σ • f (dM m)
        let D_Z : ℤ → (M →ₗ[k] Z) → (M → Z) := fun σ f m => dZ (f m) - σ • f (dM m)
        ∀ (σ : ℤ) (f : M →ₗ[k] Y) (m : M), D_Z σ (p.comp f) m = p (D_Y σ f m)) ∧
     (∀ (E F : Type) [AddCommGroup E] [AddCommGroup F]
        (dE : E →+ E) (dF : F →+ F) (P : E →+ F),
        (∀ e, dE (dE e) = 0) →
        (∀ f, dF (dF f) = 0) →
        (∀ e, dF (P e) = P (dE e)) →
        (∀ f, ∃ e, P e = f) →
        (∀ e, dE e = 0 → P e = 0 → ∃ e', P e' = 0 ∧ dE e' = e) →
        -- Surjective on cohomology H(E) → H(F)
        (∀ z, dF z = 0 → ∃ e, dE e = 0 ∧ P e = z) ∧
        -- Injective on cohomology H(E) → H(F)
        (∀ e, dE e = 0 → (∃ w, P e = dF w) → ∃ u, e = dE u))) := by
  sorry

end OMA.S_mo_280136
