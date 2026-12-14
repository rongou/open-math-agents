import Mathlib.RingTheory.WittVector.Basic

namespace OMA.S_mo_95153

/-!
# Explicit Description of `𝒪^{cris}_n` in Fontaine–Messing (MathOverflow 95153)

In Section II.1.4 of *p-adic periods and p-adic étale cohomology*, Fontaine and Messing construct
a canonical ring homomorphism `W_n(A) → 𝒪^{cris}_n(A)` for any `k`-algebra `A` via
`(a_0, ..., a_{n-1}) ↦ â_0^{p^n} + p â_1^{p^{n-1}} + ... + p^{n-1} â_{n-1}^p`, generalizing
the special case `W_n(𝒪_{K̄}/p) → 𝒪_{K̄}/p^n` of Section I.1.3.

The key insight resolving the question of why one does not need `𝒪^{cris}_n(A) → A` to be
surjective is that the morphism is defined on each individual PD-thickening `π : B ↠ A` (with
`p^n = 0` in `B` and `y^p ∈ p · ker π` for all `y ∈ ker π`) by lifting to `B` and applying the
`n`-th Witt ghost component. Lift-independence forces automatic compatibility `f ∘ θ_{n,B₁} = θ_{n,B₂}`
along every morphism `f : B₁ → B₂` of thickenings over `A`, yielding a canonical compatible system
in `𝒪^{cris}_n(A) = lim_B B` for every `k`-algebra `A`.

We formalize:
1. Existence and uniqueness of the Fontaine–Messing ring homomorphism `θ : WittVector p A →+* B`
   satisfying `θ ∘ WittVector.map π = WittVector.ghostComponent n` for every PD-thickening `π : B ↠ A`
   killed by `p^n`, together with the explicit lift formula
   `θ(a) = ∑_{i < n} p^i · (b i)^{p^{n-i}}`, truncation to the first `n` Witt coordinates `W_n(A)`,
   and reduction `π(θ(a)) = (a.coeff 0)^{p^n}` when `p = 0` in `A`.
2. Automatic functorial compatibility `f ∘ θ₁ = θ₂` along every morphism `f : B₁ →+* B₂` of
   PD-thickenings over `A`.
3. Verification that the canonical reduction `R ⧸ (p^n) →+* R ⧸ (p)` (as in I.1.3 for `R = 𝒪_{K̄}`)
   is a PD-thickening for every commutative ring `R` and every `n ≥ 1`.
-/

/-- A surjective ring thickening `π : B ↠ A` killed by `p^n` whose kernel satisfies the
divided-power `p`-th power condition `y^p ∈ p · ker π` (holding in every PD-thickening since
`y^p = p! · γ_p(y) = p · ((p - 1)! · γ_p(y))`, as well as for `R / (p^n) ↠ R / (p)`). -/
def IsPDThickeningMod (p n : ℕ) {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A) : Prop :=
  Function.Surjective π ∧
  (p : B) ^ n = 0 ∧
  ∀ y : B, π y = 0 → ∃ z : B, π z = 0 ∧ y ^ p = (p : B) * z

/-- Universal characterization of the Fontaine–Messing ring homomorphism
`θ : WittVector p A →+* B`: pulling back along `WittVector.map π` recovers the `n`-th Witt
ghost component on `WittVector p B`. -/
def IsFontaineMessingMap (p n : ℕ) [Fact (Nat.Prime p)] {B A : Type*} [CommRing B] [CommRing A]
    (π : B →+* A) (θ : WittVector p A →+* B) : Prop :=
  θ.comp (WittVector.map π) = WittVector.ghostComponent n

/-- Fontaine–Messing explicit construction of `W_n(A) → 𝒪^{cris}_n(A)`:
1. For every prime `p`, every `n ≥ 1`, and every PD-thickening `π : B ↠ A` killed by `p^n`,
   there exists a unique ring homomorphism `θ : WittVector p A →+* B` satisfying
   `θ ∘ WittVector.map π = WittVector.ghostComponent n`; it evaluates via the explicit lift
   formula `θ(a) = ∑_{i < n} p^i · (b i)^{p^{n-i}}`, depends only on the first `n` Witt
   coordinates `W_n(A)`, and satisfies `π(θ(a)) = (a.coeff 0)^{p^n}` whenever `(p : A) = 0`.
2. Compatibility across thickenings: for any morphism `f : B₁ →+* B₂` of PD-thickenings over `A`
   (`π₂ ∘ f = π₁`), we have `f ∘ θ₁ = θ₂`, so `(θ_{n,B})_B` is automatically a compatible global
   section in `𝒪^{cris}_n(A)`.
3. Section I.1.3 special case: for every commutative ring `R`, the canonical quotient map
   `R ⧸ (p^n) →+* R ⧸ (p)` satisfies `IsPDThickeningMod p n`. -/
theorem main :
    ∀ (p n : ℕ) [Fact (Nat.Prime p)], 1 ≤ n →
      (∀ {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A),
        IsPDThickeningMod p n π →
        ∃! θ : WittVector p A →+* B,
          IsFontaineMessingMap p n π θ ∧
          (∀ (a : WittVector p A) (b : ℕ → B),
            (∀ i < n, π (b i) = a.coeff i) →
            θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i))) ∧
          (∀ a₁ a₂ : WittVector p A,
            (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂) ∧
          ((p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n))) ∧
      (∀ {B₁ B₂ A : Type*} [CommRing B₁] [CommRing B₂] [CommRing A]
        (π₁ : B₁ →+* A) (π₂ : B₂ →+* A) (f : B₁ →+* B₂)
        (θ₁ : WittVector p A →+* B₁) (θ₂ : WittVector p A →+* B₂),
        IsPDThickeningMod p n π₁ →
        IsPDThickeningMod p n π₂ →
        π₂.comp f = π₁ →
        IsFontaineMessingMap p n π₁ θ₁ →
        IsFontaineMessingMap p n π₂ θ₂ →
        f.comp θ₁ = θ₂) ∧
      (∀ (R : Type*) [CommRing R],
        ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
          (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
          IsPDThickeningMod p n π) := by
  sorry

end OMA.S_mo_95153
