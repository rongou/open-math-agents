import Mathlib.Algebra.Group.Prod

/-!
# Relative de Rham Cohomology of a Smooth Map (Bott & Tu's Mapping Cone)

Formalization of the algebraic and cohomological properties of Bott & Tu's
relative complex `C^q(f) = A_M^q × A_S^{q-1}` for a cochain map `f^* : A_M → A_S`:
1. `d_f^2 = 0` and the short exact sequence `0 → A_S[-1] → C(f) → A_M → 0`.
2. Exactness of the induced long exact sequence at `H^q(M)`, `H^q(S)`, and `H^{q+1}(f)`.
3. Graded-Leibniz algebra product on `C(f)`, associativity, and multiplicativity of `β`.
4. Cochain homotopy invariance `C(f) ≃ C(g)`.
5. Quasi-isomorphism `H^q(ker f^*) ≅ H^q(f)` when `f^*` is degreewise surjective.
-/

namespace OMA.S_mo_275349

/-- Differential on Bott & Tu's relative complex `C^q(f) = A_M × A_S`:
`d_f(ω, θ) = (d_M ω, f^* ω - d_S θ)`. -/
def coneDiff {A_M A_S : Type} [Sub A_S]
    (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
    (q : ℤ) (x : A_M × A_S) : A_M × A_S :=
  (dM q x.1, fStar q x.1 - dS (q - 1) x.2)

/-- Inclusion `α(θ) = (0, θ)` from `A_S^{q-1}` into `C^q(f)`. -/
def coneAlpha {A_M A_S : Type} [Zero A_M] (θ : A_S) : A_M × A_S :=
  (0, θ)

/-- Projection `β(ω, θ) = ω` from `C^q(f)` onto `A_M^q`. -/
def coneBeta {A_M A_S : Type} (x : A_M × A_S) : A_M :=
  x.1

/-- Graded sign action `(-1)^p · a` on an additive group. -/
def signAction {A : Type} [Neg A] (p : ℤ) (a : A) : A :=
  if p % 2 = 0 then a else -a

/-- Algebra product on `C(f)`: `(ω₁, θ₁) · (ω₂, θ₂) = (ω₁ · ω₂, θ₁ · f^*(ω₂))`. -/
def coneProd {A_M A_S : Type}
    (mulM : A_M → A_M → A_M) (mulS : A_S → A_S → A_S)
    (fStar : ℤ → A_M → A_S) (q : ℤ)
    (x₁ x₂ : A_M × A_S) : A_M × A_S :=
  (mulM x₁.1 x₂.1, mulS x₁.2 (fStar q x₂.1))

/-- Cochain isomorphism `Φ_K(ω, θ) = (ω, θ - K ω)` induced by a homotopy `K`. -/
def coneHomotopyMap {A_M A_S : Type} [Sub A_S]
    (K : ℤ → A_M → A_S) (q : ℤ) (x : A_M × A_S) : A_M × A_S :=
  (x.1, x.2 - K q x.1)

/-- Inclusion `ι(ω) = (ω, 0)` of the kernel subcomplex `ker f^*` into `C(f)`. -/
def coneEmbed {A_M A_S : Type} [Zero A_S] (ω : A_M) : A_M × A_S :=
  (ω, 0)

theorem main :
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S),
      (∀ q a b, dM q (a + b) = dM q a + dM q b) →
      (∀ q a b, dS q (a - b) = dS q a - dS q b) →
      (∀ q a b, fStar q (a + b) = fStar q a + fStar q b) →
      (∀ q ω, dM (q + 1) (dM q ω) = 0) →
      (∀ q θ, dS (q + 1) (dS q θ) = 0) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ q x, coneDiff dM dS fStar (q + 1) (coneDiff dM dS fStar q x) = 0) ∧
      (∀ θ : A_S, coneBeta (coneAlpha (A_M := A_M) θ) = 0) ∧
      Function.Injective (coneAlpha (A_M := A_M) (A_S := A_S)) ∧
      Function.Surjective (coneBeta (A_M := A_M) (A_S := A_S)) ∧
      (∀ x : A_M × A_S, coneBeta x = 0 ↔ ∃ θ, coneAlpha θ = x) ∧
      (∀ q θ, coneDiff dM dS fStar (q + 1) (coneAlpha θ) = coneAlpha (-dS q θ)) ∧
      (∀ q x, dM q (coneBeta x) = coneBeta (coneDiff dM dS fStar q x))) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S),
      (∀ q, dM q 0 = 0) →
      (∀ q a b, dS q (a - b) = dS q a - dS q b) →
      (∀ q, dS q 0 = 0) →
      (∀ q, fStar q 0 = 0) →
      (∀ q a b, fStar q (a - b) = fStar q a - fStar q b) →
      (∀ q ω, dM (q + 1) (dM q ω) = 0) →
      (∀ q θ, dS (q + 1) (dS q θ) = 0) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ q ω, dM q ω = 0 →
        ((∃ x : A_M × A_S, coneDiff dM dS fStar q x = 0 ∧ ∃ η, coneBeta x - ω = dM (q - 1) η) ↔
         (∃ θ, fStar q ω = dS (q - 1) θ))) ∧
      (∀ q θ, dS q θ = 0 →
        ((∃ x : A_M × A_S, coneDiff dM dS fStar q x = coneAlpha θ) ↔
         (∃ ω η, dM q ω = 0 ∧ θ - fStar q ω = dS (q - 1) η))) ∧
      (∀ q x, coneDiff dM dS fStar (q + 1) x = 0 →
        ((∃ θ, dS q θ = 0 ∧ ∃ y, x - coneAlpha θ = coneDiff dM dS fStar q y) ↔
         (∃ η, coneBeta x = dM q η)))) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S)
      (mulM : A_M → A_M → A_M) (mulS : A_S → A_S → A_S),
      (∀ a b c, mulM (mulM a b) c = mulM a (mulM b c)) →
      (∀ a b c, mulS (mulS a b) c = mulS a (mulS b c)) →
      (∀ a b c, mulS (a - b) c = mulS a c - mulS b c) →
      (∀ a b, mulS a (-b) = -mulS a b) →
      (∀ p q ω₁ ω₂, fStar (p + q) (mulM ω₁ ω₂) = mulS (fStar p ω₁) (fStar q ω₂)) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ p q ω₁ ω₂,
        dM (p + q) (mulM ω₁ ω₂) =
          mulM (dM p ω₁) ω₂ + signAction p (mulM ω₁ (dM q ω₂))) →
      (∀ p q θ₁ θ₂,
        dS (p + q) (mulS θ₁ θ₂) =
          mulS (dS p θ₁) θ₂ + signAction p (mulS θ₁ (dS q θ₂))) →
      (∀ p q x₁ x₂,
        coneDiff dM dS fStar (p + q) (coneProd mulM mulS fStar q x₁ x₂) =
          coneProd mulM mulS fStar q (coneDiff dM dS fStar p x₁) x₂ +
            (signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).1,
             signAction p (coneProd mulM mulS fStar (q + 1) x₁ (coneDiff dM dS fStar q x₂)).2)) ∧
      (∀ q r x₁ x₂ x₃,
        coneProd mulM mulS fStar r (coneProd mulM mulS fStar q x₁ x₂) x₃ =
          coneProd mulM mulS fStar (q + r) x₁ (coneProd mulM mulS fStar r x₂ x₃)) ∧
      (∀ q x₁ x₂,
        coneBeta (coneProd mulM mulS fStar q x₁ x₂) = mulM (coneBeta x₁) (coneBeta x₂))) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar gStar K : ℤ → A_M → A_S),
      (∀ q a b, dS q (a - b) = dS q a - dS q b) →
      (∀ q ω, fStar q ω - gStar q ω = dS (q - 1) (K q ω) + K (q + 1) (dM q ω)) →
      (∀ q x, coneHomotopyMap K (q + 1) (coneDiff dM dS fStar q x) =
        coneDiff dM dS gStar q (coneHomotopyMap K q x)) ∧
      (∀ q x, coneHomotopyMap (fun i ω => -K i ω) q (coneHomotopyMap K q x) = x) ∧
      (∀ q x, coneHomotopyMap K q (coneHomotopyMap (fun i ω => -K i ω) q x) = x)) ∧
    (∀ {A_M A_S : Type} [AddCommGroup A_M] [AddCommGroup A_S]
      (dM : ℤ → A_M → A_M) (dS : ℤ → A_S → A_S) (fStar : ℤ → A_M → A_S),
      (∀ q a b, dM q (a - b) = dM q a - dM q b) →
      (∀ q ω, dM (q + 1) (dM q ω) = 0) →
      (∀ q, dS q 0 = 0) →
      (∀ q a b, fStar q (a - b) = fStar q a - fStar q b) →
      (∀ q ω, dS q (fStar q ω) = fStar (q + 1) (dM q ω)) →
      (∀ q, Function.Surjective (fStar q)) →
      (∀ q x, coneDiff dM dS fStar q x = 0 →
        ∃ ω η, dM q ω = 0 ∧ fStar q ω = 0 ∧
          x - coneEmbed ω = coneDiff dM dS fStar (q - 1) (coneEmbed η)) ∧
      (∀ q ω y, fStar q ω = 0 →
        coneEmbed ω = coneDiff dM dS fStar (q - 1) y →
        ∃ η, fStar (q - 1) η = 0 ∧ ω = dM (q - 1) η)) := by
  sorry

end OMA.S_mo_275349
