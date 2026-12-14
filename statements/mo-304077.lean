import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
# Greenberg's Proposition 2: Norm Surjectivity on Roots of Unity and Minus-Part Ideal Classes in Cyclotomic Z_l-Extensions

This file formalizes the mathematical resolution of MathOverflow question 304077
concerning Ralph Greenberg's proof of Proposition 2 in
*On a Certain l-Adic Representation* (Inventiones Mathematicae, 1973).

Given a totally imaginary abelian extension k / Q and its cyclotomic Z_l-extension
K / k with nth layer k_n, Galois group Gal(k_n / k) = <sigma> of order l^n, and
complex conjugation J:
1. For every prime l, e >= 1 (with e >= 2 when l = 2), n >= 0, and l not dividing u,
   the cyclotomic norm exponent sum_{j < l^n} (1 + u * l^e)^j equals l^n * t with
   gcd(t, l) = 1 (Lifting the Exponent). Consequently, the norm map N_{n,0} is
   surjective from the roots of unity of k_n onto the roots of unity of k (both on
   the prime-to-l part and on the l-power part).
2. Because k_n / k^+ is abelian, complex conjugation J commutes with sigma
   (J * sigma * J = sigma), rather than anti-commuting (J * sigma * J = sigma^{-1},
   i.e., sigma * J * sigma * J = id); commutativity and anti-commutativity together
   force sigma^2 = id, which is impossible when sigma has odd prime-power order l^n.
3. Combining J * sigma = sigma * J, root-of-unity norm surjectivity, and Hilbert's
   Theorem 90 yields the complete chain of Greenberg's Proposition 2: for a minus-part
   ideal a with a^{sigma - 1} = (alpha), beta = alpha^{1 - J}, and b = a^{1 - J},
   there exist a root of unity w with N_{n,0}(w) = N_{n,0}(beta) and an element gamma
   with beta = w * gamma^{sigma - 1}, hence b^{sigma - 1} = (gamma)^{sigma - 1} and
   b * (gamma)^{-1} is a sigma-invariant ideal in the class of b.
4. Reconciling the ideal computation with a * J(a) = (delta): unconditionally
   b^{sigma - 1} = (alpha)^2 * (delta)^{1 - sigma}, and under J * sigma = sigma * J
   we have (delta)^{sigma - 1} = (alpha * J(alpha)), so the expression collapses
   directly to (alpha^{1 - J}) = (beta).
-/

namespace OMA.S_mo_304077

/-- Geometric sum `sum_{j = 0}^{m - 1} q^j` in `Nat`. -/
def geomSum (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => geomSum q m + q ^ m

/-- The `j`-th iterate of a group endomorphism `σ : G →* G`. -/
def iterHom {G : Type*} [CommGroup G] (σ : G →* G) : ℕ → G →* G
  | 0 => MonoidHom.id G
  | j + 1 => σ.comp (iterHom σ j)

/-- The cyclic norm `N_m(x) = ∏_{j = 0}^{m - 1} σ^j(x)` associated to `σ : G →* G`. -/
def normOp {G : Type*} [CommGroup G] (σ : G →* G) : ℕ → G → G
  | 0, _ => 1
  | m + 1, x => normOp σ m x * iterHom σ m x

/-- Part 1: Lifting the Exponent for the cyclotomic norm exponent and surjectivity of
`N_{n,0}` on prime-to-`ℓ`, `ℓ`-power, and full roots of unity. -/
def Part1 : Prop :=
  (∀ (ℓ e n u : ℕ), Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
    ∃ t : ℕ, geomSum (1 + u * ℓ ^ e) (ℓ ^ n) = ℓ ^ n * t ∧ Nat.Coprime t ℓ) ∧
  (∀ {G : Type*} [CommGroup G] (σ : G →* G) (ℓ e n u : ℕ) (ζ : G),
    Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
    ζ ^ (ℓ ^ (e + n)) = 1 → σ ζ = ζ ^ (1 + u * ℓ ^ e) →
    ∀ r : ℕ, ∃ m : ℕ, normOp σ (ℓ ^ n) (ζ ^ m) = (ζ ^ (ℓ ^ n)) ^ r) ∧
  (∀ {G : Type*} [CommGroup G] (σ : G →* G) (ℓ n s : ℕ) (a : G),
    Nat.Coprime ℓ s → 1 ≤ s → σ a = a → a ^ s = 1 →
    ∃ m : ℕ, normOp σ (ℓ ^ n) (a ^ m) = a) ∧
  (∀ {G : Type*} [CommGroup G] (σ : G →* G) (ℓ e n u s : ℕ) (ζ a : G),
    Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
    Nat.Coprime ℓ s → 1 ≤ s →
    ζ ^ (ℓ ^ (e + n)) = 1 → σ ζ = ζ ^ (1 + u * ℓ ^ e) →
    σ a = a → a ^ (s * ℓ ^ e) = 1 →
    (∀ y : G, σ y = y → y ^ (ℓ ^ e) = 1 → ∃ r : ℕ, y = (ζ ^ (ℓ ^ n)) ^ r) →
    ∃ m₁ m₂ : ℕ, normOp σ (ℓ ^ n) (a ^ (ℓ ^ e * m₁) * ζ ^ m₂) = a)

/-- Part 2: Complex conjugation `J` commutes with `σ` (`J ∘ σ ∘ J = σ`); assuming
`J ∘ σ ∘ J = σ⁻¹` (i.e., `σ ∘ J ∘ σ ∘ J = id`) simultaneously forces `σ² = id`,
contradicting odd prime-power order `ℓ^n`. -/
def Part2 : Prop :=
  (∀ {G : Type*} [CommGroup G] (σ J : G →* G),
    (∀ x, J (J x) = x) → (∀ x, J (σ x) = σ (J x)) →
    ∀ x, J (σ (J x)) = σ x) ∧
  (∀ {G : Type*} [CommGroup G] (σ J : G →* G),
    (∀ x, J (J x) = x) → (∀ x, J (σ x) = σ (J x)) →
    (∀ x, σ (J (σ (J x))) = x) →
    ∀ x, σ (σ x) = x) ∧
  (∀ {G : Type*} [CommGroup G] (σ J : G →* G) (ℓ n : ℕ) (x₀ : G),
    Nat.Prime ℓ → ℓ ≠ 2 → 1 ≤ n →
    (∀ x, J (J x) = x) → (∀ x, J (σ x) = σ (J x)) →
    (∀ x, iterHom σ (ℓ ^ n) x = x) → σ x₀ ≠ x₀ →
    ¬ (∀ x, σ (J (σ (J x))) = x))

/-- Part 3: Full algebraic chain of Greenberg (1973) Proposition 2 from `J ∘ σ = σ ∘ J`,
root-of-unity norm surjectivity, and Hilbert's Theorem 90. -/
def Part3 : Prop :=
  ∀ {K I : Type*} [CommGroup K] [CommGroup I]
    (pr : K →* I) (σK JK : K →* K) (σI JI : I →* I)
    (ℓ e n u s : ℕ) (ζ : K),
    Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
    Nat.Coprime ℓ s → 1 ≤ s →
    (∀ x, iterHom σK (ℓ ^ n) x = x) →
    (∀ x, JK (JK x) = x) →
    (∀ x, JK (σK x) = σK (JK x)) →
    (∀ y, iterHom σI (ℓ ^ n) y = y) →
    (∀ y, JI (JI y) = y) →
    (∀ y, JI (σI y) = σI (JI y)) →
    (∀ x, pr (σK x) = σI (pr x)) →
    (∀ x, pr (JK x) = JI (pr x)) →
    pr ζ = 1 → ζ ^ (ℓ ^ (e + n)) = 1 → σK ζ = ζ ^ (1 + u * ℓ ^ e) →
    (∀ x : K, pr x = 1 → σK x = x → x * JK x = 1 → x ^ (s * ℓ ^ e) = 1) →
    (∀ y : K, pr y = 1 → σK y = y → y ^ (ℓ ^ e) = 1 → ∃ r : ℕ, y = (ζ ^ (ℓ ^ n)) ^ r) →
    (∀ x : K, normOp σK (ℓ ^ n) x = 1 → ∃ γ : K, x = σK γ * γ⁻¹) →
    ∀ (a : I) (α : K), σI a * a⁻¹ = pr α →
      let β := α * (JK α)⁻¹
      let b := a * (JI a)⁻¹
      σI b * b⁻¹ = pr β ∧
      pr (normOp σK (ℓ ^ n) β) = 1 ∧
      σK (normOp σK (ℓ ^ n) β) = normOp σK (ℓ ^ n) β ∧
      normOp σK (ℓ ^ n) β * JK (normOp σK (ℓ ^ n) β) = 1 ∧
      ∃ (w γ : K),
        pr w = 1 ∧
        normOp σK (ℓ ^ n) w = normOp σK (ℓ ^ n) β ∧
        β = w * (σK γ * γ⁻¹) ∧
        σI b * b⁻¹ = σI (pr γ) * (pr γ)⁻¹ ∧
        σI (b * (pr γ)⁻¹) = b * (pr γ)⁻¹

/-- Part 4: Reconciliation of the ideal identity with `a * J(a) = (δ)`. -/
def Part4 : Prop :=
  (∀ {K I : Type*} [CommGroup K] [CommGroup I]
    (pr : K →* I) (σI JI : I →* I) (a : I) (α δ : K),
    σI a * a⁻¹ = pr α → a * JI a = pr δ →
    let b := a * (JI a)⁻¹
    σI b * b⁻¹ = pr α ^ 2 * (pr δ * (σI (pr δ))⁻¹)) ∧
  (∀ {K I : Type*} [CommGroup K] [CommGroup I]
    (pr : K →* I) (JK : K →* K) (σI JI : I →* I) (a : I) (α δ : K),
    (∀ y, JI (σI y) = σI (JI y)) →
    (∀ x, pr (JK x) = JI (pr x)) →
    σI a * a⁻¹ = pr α → a * JI a = pr δ →
    σI (pr δ) * (pr δ)⁻¹ = pr (α * JK α) ∧
    pr α ^ 2 * (pr δ * (σI (pr δ))⁻¹) = pr (α * (JK α)⁻¹))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_304077
